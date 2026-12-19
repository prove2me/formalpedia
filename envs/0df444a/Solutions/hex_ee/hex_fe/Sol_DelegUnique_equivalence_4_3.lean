-- Prove2me | solution 1 for DelegUnique.equivalence_4_3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T21:10:59.669545+00:00
-- url     : https://prove2.me/submissions/4b2e888e-b45b-4476-b9cc-0bde91f2302c

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
namespace DelegUnique

/-- **Equivalence (4.3)** (arXiv:2602.21470v1, Section 4, p. 18). For every profile `a*`, `δ_{a*}` is
the unique CCE of `G = (A, u)` if and only if it is the unique IRCP of `G' = (A, u')` with
`u'_i(a) = u_i(a) − u_i(a*_i, a_{-i})`. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) :
    CCE u = {pureDist aStar} ↔ IRCP (transformedGame u aStar) = {pureDist aStar} := by
  classical
  set u' := transformedGame u aStar
  have hCCE_eq : CCE u = CCE u' := by
    ext μ
    simp only [CCE, Set.mem_setOf_eq]
    refine and_congr_right fun _ => forall₂_congr fun i b => ?_
    have hdiff : expU u' μ i - devU u' μ i b = expU u μ i - devU u μ i b := by
      simp only [expU, devU, u', transformedGame, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Function.update_idem]
      ring
    constructor <;> intro hle <;> linarith
  have hCCE_sub_IRCP : CCE u' ⊆ IRCP u' := by
    intro μ hμ
    refine ⟨hμ.1, fun i ν c ⟨hν, hmix⟩ => ?_⟩
    calc c = ∑ a, μ a * c := by rw [← Finset.sum_mul, hμ.1.2, one_mul]
      _ ≤ ∑ a, μ a * mixedAgainst u' i ν a :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmix a) (hμ.1.1 a)
      _ = ∑ b, ν b * devU u' μ i b := by
          simp only [mixedAgainst, devU, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ b, ν b * expU u' μ i :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hμ.2 i b) (hν.1 b)
      _ = expU u' μ i := by rw [← Finset.sum_mul, hν.2, one_mul]
  have hpure_dist : IsDist (pureDist aStar) :=
    ⟨fun a => by simp only [pureDist]; split_ifs <;> norm_num, by simp [pureDist]⟩
  have hguar0 : ∀ i : ι, Guarantees u' i (pureLottery (aStar i)) 0 := by
    intro i
    refine ⟨⟨fun x => by simp only [pureLottery]; split_ifs <;> norm_num, by simp [pureLottery]⟩, ?_⟩
    intro a
    simp only [mixedAgainst, pureLottery, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, u', transformedGame,
      Function.update_idem, sub_self, le_refl]
  constructor
  · intro hCCE
    rw [hCCE_eq] at hCCE
    have hstar_CCE : pureDist aStar ∈ CCE u' := by rw [hCCE]; exact Set.mem_singleton _
    have hstar_IRCP : pureDist aStar ∈ IRCP u' := hCCE_sub_IRCP hstar_CCE
    ext ρ
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hρ
      by_cases hι : IsEmpty ι
      · funext a
        have ha : a = aStar := funext fun i => (hι.false i).elim
        rw [ha]
        have h1 : ∑ x : ∀ i, A i, ρ x = ρ aStar := by
          rw [Finset.sum_eq_single aStar]
          · intro b _ hb; exact absurd (funext fun i => (hι.false i).elim) hb
          · intro h; exact absurd (Finset.mem_univ aStar) h
        have h2 := hρ.1.2
        rw [h1] at h2
        simp [pureDist, h2]
      · rw [not_isEmpty_iff] at hι
        -- Tight set T
        let T := {p : Σ i : ι, A i // u p.1 (Function.update aStar p.1 p.2) = u p.1 aStar}
        let S := {a : ∀ i, A i // a ≠ aStar}
        have hS_ne : Nonempty S := by
          obtain ⟨i₀⟩ := hι
          have hcard : 1 < Fintype.card (A i₀) := by have := hA i₀; omega
          obtain ⟨b₀, hb₀⟩ := Fintype.exists_ne_of_one_lt_card hcard (aStar i₀)
          exact ⟨⟨Function.update aStar i₀ b₀, fun heq => hb₀ (by simpa using congr_fun heq i₀)⟩⟩
        let ΔS : Set (S → ℝ) := {p | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}
        have hΔS_ne : ΔS.Nonempty := by
          obtain ⟨a₀⟩ := hS_ne
          exact ⟨fun a => if a = a₀ then 1 else 0,
            fun a => by dsimp only; split_ifs <;> norm_num, by rw [Finset.sum_eq_single a₀ (fun x _ hx => if_neg hx) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]⟩
        have hΔS_conv : Convex ℝ ΔS := by
          rintro x hx y hy a b ha hb hab
          refine ⟨fun s => add_nonneg (mul_nonneg ha (hx.1 s)) (mul_nonneg hb (hy.1 s)), ?_⟩
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
        have hΔS_comp : IsCompact ΔS := by
          have hcl : IsClosed ΔS := by
            have h1 : IsClosed {p : S → ℝ | ∀ a, 0 ≤ p a} := by
              simpa [Set.setOf_forall] using isClosed_iInter fun a =>
                isClosed_le continuous_const (continuous_apply a)
            have h2 : IsClosed {p : S → ℝ | ∑ a, p a = 1} :=
              isClosed_eq (continuous_finset_sum _ fun a _ => continuous_apply a) continuous_const
            exact h1.inter h2
          have hsub : ΔS ⊆ Set.Icc (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) := by
            rintro p ⟨hnn, hsum⟩
            exact ⟨hnn, fun a => by
              have := Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ a); linarith⟩
          exact isCompact_Icc.of_isClosed_subset hcl hsub
        let L : (S → ℝ) →ₗ[ℝ] (T → ℝ) :=
          { toFun := fun p t => ∑ a : S, p a * (u t.1.1 a.1 - u t.1.1 (Function.update a.1 t.1.1 t.1.2))
            map_add' := fun p q => by
              ext t; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun r p => by
              ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ => by ring }
        let K : Set (T → ℝ) := L '' ΔS
        let C : Set (T → ℝ) := {v | ∀ t, 0 ≤ v t}
        have hK_comp : IsCompact K := hΔS_comp.image L.continuous_of_finiteDimensional
        have hK_conv : Convex ℝ K := hΔS_conv.linear_image L
        have hC_cl : IsClosed C := by
          simpa [C, Set.setOf_forall] using isClosed_iInter fun t =>
            isClosed_le continuous_const (continuous_apply t)
        have hC_conv : Convex ℝ C := by
          rintro x hx y hy a b ha hb _ t
          exact add_nonneg (mul_nonneg ha (hx t)) (mul_nonneg hb (hy t))
        have hdisj : Disjoint K C := by
          rw [Set.disjoint_left]
          rintro _ ⟨p, hp, rfl⟩ hmemC
          -- For every (i, b) not in T, u i aStar - u i (update aStar i b) > 0
          have hgap : ∀ (i : ι) (b : A i),
              u i (Function.update aStar i b) ≠ u i aStar →
              0 < u i aStar - u i (Function.update aStar i b) := by
            intro i b hne
            have hle := hstar_CCE.2 i b
            simp only [devU, expU, u', transformedGame, pureDist, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.update_eq_self, sub_self,
              Function.update_idem] at hle
            exact lt_of_le_of_ne (by linarith) (sub_ne_zero.2 hne.symm).symm
          -- Pick small ε ∈ (0, 1)
          let M := ∑ a : S, ∑ i : ι, ∑ b : A i,
            |u i a.1 - u i (Function.update a.1 i b)| + 1
          have hM_pos : 0 < M := by
            have : 0 ≤ ∑ a : S, ∑ i : ι, ∑ b : A i, |u i a.1 - u i (Function.update a.1 i b)| :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
            linarith
          let δs : Finset ℝ :=
            (Finset.univ.filter fun q : Σ i : ι, A i => u q.1 (Function.update aStar q.1 q.2) ≠ u q.1 aStar).image
              (fun q => u q.1 aStar - u q.1 (Function.update aStar q.1 q.2))
          obtain ⟨ε, hε0, hε1, hε_small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
              ∀ (i : ι) (b : A i), u i (Function.update aStar i b) ≠ u i aStar →
                ε * (M + (u i aStar - u i (Function.update aStar i b))) ≤
                  u i aStar - u i (Function.update aStar i b) := by
            by_cases hδ : δs.Nonempty
            · set d := δs.min' hδ
              have hd_pos : 0 < d := by
                rcases Finset.mem_image.1 (Finset.min'_mem δs hδ) with ⟨q, hq, hqd⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
                dsimp only [d]; rw [← hqd]; exact hgap q.1 q.2 hq
              refine ⟨min (1 / 2) (d / (M + d)), lt_min (by norm_num) (div_pos hd_pos (by linarith)),
                lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun i b hne => ?_⟩
              have hg := hgap i b hne
              have hd_le : d ≤ u i aStar - u i (Function.update aStar i b) := by
                apply Finset.min'_le
                exact Finset.mem_image.2 ⟨⟨i, b⟩, by simp [hne], rfl⟩
              have hε_le : min (1 / 2) (d / (M + d)) ≤ d / (M + d) := min_le_right _ _
              have h1 : d / (M + d) * (M + (u i aStar - u i (Function.update aStar i b))) ≤
                  u i aStar - u i (Function.update aStar i b) := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
                nlinarith
              calc min (1 / 2) (d / (M + d)) * (M + (u i aStar - u i (Function.update aStar i b)))
                  ≤ d / (M + d) * (M + (u i aStar - u i (Function.update aStar i b))) :=
                    mul_le_mul_of_nonneg_right hε_le (by linarith)
                _ ≤ u i aStar - u i (Function.update aStar i b) := h1
            · refine ⟨1 / 2, by norm_num, by norm_num, fun i b hne => ?_⟩
              exfalso; apply hδ
              exact ⟨_, Finset.mem_image.2 ⟨⟨i, b⟩, by simp [hne], rfl⟩⟩
          let μ : (∀ i, A i) → ℝ := fun a =>
            if h : a = aStar then 1 - ε else ε * p ⟨a, h⟩
          have hμ_dist : IsDist μ := by
            refine ⟨fun a => ?_, ?_⟩
            · dsimp only [μ]; split_ifs with h
              · linarith
              · exact mul_nonneg hε0.le (hp.1 ⟨a, h⟩)
            · have hsplit : ∑ a : ∀ i, A i, μ a = μ aStar + ∑ a ∈ Finset.univ.erase aStar, μ a :=
                (Finset.add_sum_erase _ _ (Finset.mem_univ aStar)).symm
              rw [hsplit]
              have h1 : μ aStar = 1 - ε := by simp [μ]
              have h2 : ∑ a ∈ Finset.univ.erase aStar, μ a = ε * ∑ a : S, p a := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun a ha => ⟨a, Finset.ne_of_mem_erase ha⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro a₁ _ a₂ _ heq; exact congr_arg Subtype.val heq
                · intro s _; exact ⟨s.1, Finset.mem_erase.2 ⟨s.2, Finset.mem_univ _⟩, rfl⟩
                · intro a ha; simp [μ, Finset.ne_of_mem_erase ha]
              rw [h1, h2, hp.2]; ring
          have hμ_CCE : μ ∈ CCE u := by
            refine ⟨hμ_dist, fun i b => ?_⟩
            have hdiff : expU u μ i - devU u μ i b =
                (1 - ε) * (u i aStar - u i (Function.update aStar i b)) +
                ε * ∑ a : S, p a * (u i a.1 - u i (Function.update a.1 i b)) := by
              simp only [expU, devU, ← Finset.sum_sub_distrib]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)]
              have h1 : μ aStar * u i aStar - μ aStar * u i (Function.update aStar i b) =
                  (1 - ε) * (u i aStar - u i (Function.update aStar i b)) := by simp [μ]; ring
              have h2 : ∑ a ∈ Finset.univ.erase aStar, (μ a * u i a - μ a * u i (Function.update a i b)) =
                  ε * ∑ a : S, p a * (u i a.1 - u i (Function.update a.1 i b)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun a ha => ⟨a, Finset.ne_of_mem_erase ha⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro a₁ _ a₂ _ heq; exact congr_arg Subtype.val heq
                · intro s _; exact ⟨s.1, Finset.mem_erase.2 ⟨s.2, Finset.mem_univ _⟩, rfl⟩
                · intro a ha; simp [μ, Finset.ne_of_mem_erase ha]; ring
              rw [h1, h2]
            by_cases hteq : u i (Function.update aStar i b) = u i aStar
            · have hmem : 0 ≤ L p ⟨⟨i, b⟩, hteq⟩ := hmemC ⟨⟨i, b⟩, hteq⟩
              dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hmem
              rw [hteq, sub_self, mul_zero, zero_add] at hdiff
              have : 0 ≤ ε * ∑ a : S, p a * (u i a.1 - u i (Function.update a.1 i b)) :=
                mul_nonneg hε0.le hmem
              linarith
            · have hbd : -M ≤ ∑ a : S, p a * (u i a.1 - u i (Function.update a.1 i b)) := by
                have habs : |∑ a : S, p a * (u i a.1 - u i (Function.update a.1 i b))| ≤ M := by
                  calc |∑ a : S, p a * (u i a.1 - u i (Function.update a.1 i b))|
                      ≤ ∑ a : S, |p a * (u i a.1 - u i (Function.update a.1 i b))| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ = ∑ a : S, p a * |u i a.1 - u i (Function.update a.1 i b)| := by
                        refine Finset.sum_congr rfl fun a _ => ?_
                        rw [abs_mul, abs_of_nonneg (hp.1 a)]
                    _ ≤ ∑ a : S, 1 * |u i a.1 - u i (Function.update a.1 i b)| := by
                        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                        have := Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ a); linarith [hp.2]
                    _ = ∑ a : S, |u i a.1 - u i (Function.update a.1 i b)| := by simp
                    _ ≤ ∑ a : S, ∑ j : ι, ∑ c : A j, |u j a.1 - u j (Function.update a.1 j c)| := by
                        refine Finset.sum_le_sum fun a _ => ?_
                        refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
                        exact Finset.single_le_sum (f := fun c : A i => |u i a.1 - u i (Function.update a.1 i c)|) (fun c _ => abs_nonneg _) (Finset.mem_univ b)
                    _ ≤ M := by linarith
                linarith [(abs_le.1 habs).1]
              have hsm := hε_small i b hteq
              nlinarith
          rw [hCCE_eq, hCCE, Set.mem_singleton_iff] at hμ_CCE
          have hval := congr_fun hμ_CCE aStar
          simp [μ, pureDist] at hval
          linarith
        -- Apply Hahn-Banach separation
        obtain ⟨f, c₁, c₂, hKc, hc₁₂, hCc⟩ :=
          geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_cl hdisj
        have hc_neg : c₁ < 0 := by
          have h0 : (0 : T → ℝ) ∈ C := fun _ => le_refl 0
          have h0' := hCc 0 h0
          simp only [map_zero] at h0'
          linarith
        let w : T → ℝ := fun t => f (Pi.single t 1)
        have hw_nn : ∀ t : T, 0 ≤ w t := by
          intro t
          by_contra hlt
          push Not at hlt
          let r : ℝ := (|c₂| + 1) / (-w t)
          have hr_pos : 0 < r := div_pos (by positivity) (by linarith)
          have hr_mem : r • Pi.single t (1 : ℝ) ∈ C := by
            intro t'
            simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            split_ifs
            · exact mul_nonneg hr_pos.le zero_le_one
            · simp
          have hgt := hCc _ hr_mem
          rw [map_smul, smul_eq_mul] at hgt
          have hval : r * w t = -(|c₂| + 1) := by
            have hne : f (Pi.single t 1) ≠ 0 := by dsimp only [w] at hlt; linarith
            dsimp only [r, w]; field_simp [hne]
          have : -(|c₂| + 1) ≤ c₂ := by linarith [neg_abs_le c₂]
          linarith
        have hf_eq : ∀ v : T → ℝ, f v = ∑ t : T, w t * v t := by
          intro v
          have hv : v = ∑ t : T, v t • Pi.single t (1 : ℝ) := by
            ext t'
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_single t']
            · simp
            · intro x _ hx; simp [hx.symm]
            · simp
          conv_lhs => rw [hv]
          rw [map_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [map_smul, smul_eq_mul]; ring
        have hlt_all : ∀ a : S, ∑ t : T, w t * (u t.1.1 a.1 - u t.1.1 (Function.update a.1 t.1.1 t.1.2)) < 0 := by
          intro a
          let ea : S → ℝ := fun x => if x = a then 1 else 0
          have hea : ea ∈ ΔS := ⟨fun x => by simp only [ea]; split_ifs <;> norm_num, by simp only [ea]; rw [Finset.sum_eq_single a (fun x _ hx => if_neg hx) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]⟩
          have hLa : L ea ∈ K := ⟨ea, hea, rfl⟩
          have hfl := lt_trans (hKc _ hLa) hc_neg
          rw [hf_eq] at hfl
          have hval : ∀ t : T, L ea t = u t.1.1 a.1 - u t.1.1 (Function.update a.1 t.1.1 t.1.2) := by
            intro t; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ea, ite_mul, one_mul, zero_mul]; rw [Finset.sum_eq_single a (fun x _ hx => if_neg hx) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          simpa [hval] using hfl
        -- Hart-Schmeidler product distribution to force w t = 0 for t.1.2 ≠ aStar t.1.1
        let Wi : ι → ℝ := fun i => ∑ t ∈ Finset.univ.filter (fun t : T => t.1.1 = i), w t
        have hWi_nn : ∀ i, 0 ≤ Wi i := fun i => Finset.sum_nonneg fun t _ => hw_nn t
        let p : ∀ i : ι, A i → ℝ := fun i b =>
          if hW : Wi i = 0 then pureLottery (aStar i) b
          else (if hT : u i (Function.update aStar i b) = u i aStar then w ⟨⟨i, b⟩, hT⟩ else 0) / Wi i
        have hp_mixed : IsMixedProfile p := by
          intro i
          by_cases hW : Wi i = 0
          · simp only [p, hW, ↓reduceDIte]
            exact ⟨fun b => by simp only [pureLottery]; split_ifs <;> norm_num, by simp [pureLottery]⟩
          · have hWpos : 0 < Wi i := lt_of_le_of_ne (hWi_nn i) (Ne.symm hW)
            refine ⟨fun b => ?_, ?_⟩
            · simp only [p, hW, ↓reduceDIte]
              apply div_nonneg _ hWpos.le
              split_ifs with hT
              · exact hw_nn _
              · exact le_refl 0
            · simp only [p, hW, ↓reduceDIte, ← Finset.sum_div]
              rw [div_eq_one_iff_eq hW]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun b : A i => u i (Function.update aStar i b) = u i aStar)]
              have hz : ∑ b ∈ Finset.univ.filter (fun b : A i => ¬u i (Function.update aStar i b) = u i aStar),
                  (if hT : u i (Function.update aStar i b) = u i aStar then w ⟨⟨i, b⟩, hT⟩ else 0) = 0 :=
                Finset.sum_eq_zero fun b hb => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; simp [hb]
              rw [hz, add_zero]
              refine Finset.sum_bij (fun b hb => ⟨⟨i, b⟩, (Finset.mem_filter.1 hb).2⟩) ?_ ?_ ?_ ?_
              · intro b hb; simp
              · intro b₁ _ b₂ _ heq; exact eq_of_heq (Sigma.mk.inj_iff.1 (congr_arg Subtype.val heq)).2
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                rcases t with ⟨⟨j, b⟩, hTb⟩
                dsimp only at ht; subst ht
                exact ⟨b, by simp [hTb], rfl⟩
              · intro b hb
                have hTb : u i (Function.update aStar i b) = u i aStar := (Finset.mem_filter.1 hb).2
                simp [hTb]
        have hprod_dist : IsDist (productDist p) := by
          refine ⟨fun a => Finset.prod_nonneg fun i _ => (hp_mixed i).1 (a i), ?_⟩
          simp only [productDist]; rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun i _ => (hp_mixed i).2
        have hprod_dev : ∀ i : ι, ∑ b : A i, p i b * devU u (productDist p) i b = expU u (productDist p) i := by
          intro i
          simp only [devU, expU, Finset.mul_sum]
          have hfib : ∀ b : A i, ∑ a : ∀ j, A j, p i b * (productDist p a * u i (Function.update a i b)) =
              ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = b), productDist p a * u i a := by
            intro b
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j => a i)
              (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            have hshift : ∀ s : A i,
                ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = s),
                  p i b * (productDist p a * u i (Function.update a i b)) =
                p i s * ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = b),
                  productDist p a * u i a := by
              intro s
              rw [Finset.mul_sum]
              refine Finset.sum_nbij (fun a => Function.update a i b) ?_ ?_ ?_ ?_
              · intro a _; simp [Finset.mem_filter]
              · intro a₁ ha₁ a₂ ha₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
                ext j
                by_cases hj : j = i
                · subst hj; rw [ha₁, ha₂]
                · have := congr_fun heq j; simpa [Function.update_of_ne hj] using this
              · intro a ha
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                refine ⟨Function.update a i s, by simp, ?_⟩
                ext j
                by_cases hj : j = i
                · subst hj; simp [ha]
                · simp [Function.update_of_ne hj]
              · intro a ha
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                simp only [productDist]
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
                    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
                have hprod_eq : ∏ j ∈ Finset.univ.erase i, p j (Function.update a i b j) =
                    ∏ j ∈ Finset.univ.erase i, p j (a j) :=
                  Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [hprod_eq, ha, Function.update_self]; ring
            rw [Finset.sum_congr rfl fun s _ => hshift s, ← Finset.sum_mul, (hp_mixed i).2, one_mul]
          rw [Finset.sum_congr rfl fun b _ => hfib b]
          exact Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j => a i)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun a => productDist p a * u i a)
        have hzero : ∑ a : ∀ i, A i, productDist p a *
            (∑ t : T, w t * (u t.1.1 a - u t.1.1 (Function.update a t.1.1 t.1.2))) = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hterm : ∀ t : T, ∑ a : ∀ i, A i,
              productDist p a * (w t * (u t.1.1 a - u t.1.1 (Function.update a t.1.1 t.1.2))) =
              w t * (expU u (productDist p) t.1.1 - devU u (productDist p) t.1.1 t.1.2) := by
            intro t
            simp only [expU, devU, ← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [Finset.sum_congr rfl fun t _ => hterm t]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : T => t.1.1)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hW : Wi i = 0
          · refine Finset.sum_eq_zero fun t ht => ?_
            have hwt : w t = 0 := by
              have hle : w t ≤ Wi i := Finset.single_le_sum (fun x _ => hw_nn x) ht
              linarith [hw_nn t]
            rw [hwt, zero_mul]
          · have h1 : ∑ t ∈ Finset.univ.filter (fun t : T => t.1.1 = i),
                w t * (expU u (productDist p) t.1.1 - devU u (productDist p) t.1.1 t.1.2) =
                Wi i * (expU u (productDist p) i - ∑ b : A i, p i b * devU u (productDist p) i b) := by
              have hpart1 : ∑ t ∈ Finset.univ.filter (fun t : T => t.1.1 = i),
                  w t * expU u (productDist p) t.1.1 = Wi i * expU u (productDist p) i := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun t ht => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                rw [ht]
              have hpart2 : ∑ t ∈ Finset.univ.filter (fun t : T => t.1.1 = i),
                  w t * devU u (productDist p) t.1.1 t.1.2 =
                  Wi i * ∑ b : A i, p i b * devU u (productDist p) i b := by
                rw [Finset.mul_sum]
                have hrhs : ∑ b : A i, Wi i * (p i b * devU u (productDist p) i b) =
                    ∑ b ∈ Finset.univ.filter (fun b : A i => u i (Function.update aStar i b) = u i aStar),
                      (if hT : u i (Function.update aStar i b) = u i aStar then w ⟨⟨i, b⟩, hT⟩ else 0) *
                        devU u (productDist p) i b := by
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                    (fun b : A i => u i (Function.update aStar i b) = u i aStar)]
                  have hzero2 : ∑ b ∈ Finset.univ.filter (fun b : A i => ¬u i (Function.update aStar i b) = u i aStar),
                      Wi i * (p i b * devU u (productDist p) i b) = 0 := by
                    refine Finset.sum_eq_zero fun b hb => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
                    simp [p, hW, hb]
                  rw [hzero2, add_zero]
                  refine Finset.sum_congr rfl fun b hb => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
                  simp only [p, hW, ↓reduceDIte, hb]
                  field_simp [hW]
                rw [hrhs]
                symm
                refine Finset.sum_bij (fun b hb => ⟨⟨i, b⟩, (Finset.mem_filter.1 hb).2⟩) ?_ ?_ ?_ ?_
                · intro b hb; simp
                · intro b₁ _ b₂ _ heq; exact eq_of_heq (Sigma.mk.inj_iff.1 (congr_arg Subtype.val heq)).2
                · intro t ht
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                  rcases t with ⟨⟨j, b⟩, hTb⟩; dsimp only at ht; subst ht
                  exact ⟨b, by simp [hTb], rfl⟩
                · intro b hb
                  have hTb : u i (Function.update aStar i b) = u i aStar := (Finset.mem_filter.1 hb).2
                  simp [hTb]
              simp_rw [mul_sub, Finset.sum_sub_distrib, hpart1, hpart2]
            rw [h1, hprod_dev i, sub_self, mul_zero]
        -- Since every a ≠ aStar has negative inner sum and aStar has 0, productDist p a = 0 for a ≠ aStar
        have hprod_zero : ∀ a : ∀ i, A i, a ≠ aStar → productDist p a = 0 := by
          intro a ha
          by_contra hne
          have hpos : 0 < productDist p a := lt_of_le_of_ne (hprod_dist.1 a) (Ne.symm hne)
          have hle0 : ∀ x : ∀ i, A i, productDist p x *
              (∑ t : T, w t * (u t.1.1 x - u t.1.1 (Function.update x t.1.1 t.1.2))) ≤ 0 := by
            intro x
            by_cases hx : x = aStar
            · rw [hx]
              have : ∑ t : T, w t * (u t.1.1 aStar - u t.1.1 (Function.update aStar t.1.1 t.1.2)) = 0 :=
                Finset.sum_eq_zero fun t _ => by rw [t.2, sub_self, mul_zero]
              rw [this, mul_zero]
            · exact mul_nonpos_of_nonneg_of_nonpos (hprod_dist.1 x) (hlt_all ⟨x, hx⟩).le
          have hstrict_a : productDist p a *
              (∑ t : T, w t * (u t.1.1 a - u t.1.1 (Function.update a t.1.1 t.1.2))) < 0 :=
            mul_neg_of_pos_of_neg hpos (hlt_all ⟨a, ha⟩)
          have hsum_neg : ∑ x : ∀ i, A i, productDist p x *
              (∑ t : T, w t * (u t.1.1 x - u t.1.1 (Function.update x t.1.1 t.1.2))) < 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            have hrest : ∑ x ∈ Finset.univ.erase a, productDist p x *
                (∑ t : T, w t * (u t.1.1 x - u t.1.1 (Function.update x t.1.1 t.1.2))) ≤ 0 :=
              Finset.sum_nonpos fun x _ => hle0 x
            linarith
          linarith
        have hprod_star : productDist p aStar = 1 := by
          have h1 := hprod_dist.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)] at h1
          have h2 : ∑ a ∈ Finset.univ.erase aStar, productDist p a = 0 :=
            Finset.sum_eq_zero fun a ha => hprod_zero a (Finset.ne_of_mem_erase ha)
          linarith
        have hp_star : ∀ i : ι, p i (aStar i) = 1 := by
          intro i
          by_contra hne
          have hle1 : ∀ j : ι, p j (aStar j) ≤ 1 := fun j => by
            have := Finset.single_le_sum (fun x _ => (hp_mixed j).1 x) (Finset.mem_univ (aStar j))
            linarith [(hp_mixed j).2]
          have hlt1 : p i (aStar i) < 1 := lt_of_le_of_ne (hle1 i) hne
          have hprod_lt : ∏ j : ι, p j (aStar j) < 1 := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            have hrest : ∏ j ∈ Finset.univ.erase i, p j (aStar j) ≤ 1 :=
              Finset.prod_le_one (fun j _ => (hp_mixed j).1 (aStar j)) (fun j _ => hle1 j)
            nlinarith [(hp_mixed i).1 (aStar i)]
          exact absurd hprod_star (ne_of_lt hprod_lt)
        have hw_off : ∀ t : T, t.1.2 ≠ aStar t.1.1 → w t = 0 := by
          intro t hne
          rcases t with ⟨⟨i, b⟩, hTb⟩
          dsimp only at hne
          by_cases hW : Wi i = 0
          · have hle : w ⟨⟨i, b⟩, hTb⟩ ≤ Wi i :=
              Finset.single_le_sum (fun x _ => hw_nn x) (by simp)
            linarith [hw_nn ⟨⟨i, b⟩, hTb⟩]
          · have hp_zero : p i b = 0 := by
              have hsum := (hp_mixed i).2
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (aStar i)), hp_star i] at hsum
              have hrest : ∑ x ∈ Finset.univ.erase (aStar i), p i x = 0 := by linarith
              have hle : p i b ≤ ∑ x ∈ Finset.univ.erase (aStar i), p i x :=
                Finset.single_le_sum (fun x _ => (hp_mixed i).1 x) (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
              linarith [(hp_mixed i).1 b]
            simp only [p, hW, ↓reduceDIte, hTb, div_eq_zero_iff] at hp_zero
            rcases hp_zero with h | h
            · exact h
            · exact h.elim
        let γ : ι → ℝ := fun i => w ⟨⟨i, aStar i⟩, by simp [Function.update_eq_self]⟩
        have hγ_nn : ∀ i, 0 ≤ γ i := fun i => hw_nn _
        have hpot_neg : ∀ a : ∀ i, A i, a ≠ aStar →
            ∑ i : ι, γ i * u' i a < 0 := by
          intro a ha
          have h1 := hlt_all ⟨a, ha⟩
          have heq : ∑ t : T, w t * (u t.1.1 a - u t.1.1 (Function.update a t.1.1 t.1.2)) =
              ∑ i : ι, γ i * u' i a := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : T => t.1.1)
              (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single ⟨⟨i, aStar i⟩, by simp [Function.update_eq_self]⟩]
            · rfl
            · intro t ht hne
              have hbne : t.1.2 ≠ aStar t.1.1 := by
                intro heq2
                apply hne
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                rcases t with ⟨⟨j, b⟩, hTb⟩; dsimp only at ht heq2; subst ht; subst heq2; rfl
              rw [hw_off t hbne, zero_mul]
            · intro h; exfalso; apply h; simp
          linarith
        -- Now ρ ∈ IRCP u' implies expU u' ρ i ≥ 0 for all i, so ∑_i γ i expU u' ρ i ≥ 0, forcing ρ = pureDist aStar!
        have hexp_nn : ∀ i : ι, 0 ≤ expU u' ρ i := fun i => hρ.2 i (pureLottery (aStar i)) 0 (hguar0 i)
        have hsum_nn : 0 ≤ ∑ a : ∀ i, A i, ρ a * (∑ i : ι, γ i * u' i a) := by
          have hrew : ∑ a : ∀ i, A i, ρ a * (∑ i : ι, γ i * u' i a) = ∑ i : ι, γ i * expU u' ρ i := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [expU, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [hrew]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (hγ_nn i) (hexp_nn i)
        have hρ_zero : ∀ a : ∀ i, A i, a ≠ aStar → ρ a = 0 := by
          intro a ha
          by_contra hne
          have hpos : 0 < ρ a := lt_of_le_of_ne (hρ.1.1 a) (Ne.symm hne)
          have hle0 : ∀ x : ∀ i, A i, ρ x * (∑ i : ι, γ i * u' i x) ≤ 0 := by
            intro x
            by_cases hx : x = aStar
            · rw [hx]; simp [u', transformedGame, Function.update_eq_self]
            · exact mul_nonpos_of_nonneg_of_nonpos (hρ.1.1 x) (hpot_neg x hx).le
          have hlt_sum : ∑ x : ∀ i, A i, ρ x * (∑ i : ι, γ i * u' i x) < 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            have h1 := mul_neg_of_pos_of_neg hpos (hpot_neg a ha)
            have h2 := Finset.sum_nonpos fun x (_ : x ∈ Finset.univ.erase a) => hle0 x
            linarith
          linarith
        funext a
        by_cases ha : a = aStar
        · rw [ha]
          have h1 := hρ.1.2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aStar)] at h1
          have h2 : ∑ x ∈ Finset.univ.erase aStar, ρ x = 0 :=
            Finset.sum_eq_zero fun x hx => hρ_zero x (Finset.ne_of_mem_erase hx)
          simp [pureDist]; linarith
        · simp [pureDist, ha, hρ_zero a ha]
    · rintro rfl; exact hstar_IRCP
  · intro hIRCP
    rw [hCCE_eq]
    have hstar_IRCP : pureDist aStar ∈ IRCP u' := by rw [hIRCP]; exact Set.mem_singleton _
    have hmax0 : ∀ (i : ι) (ν : A i → ℝ) (c : ℝ), Guarantees u' i ν c → c ≤ 0 := by
      intro i ν c hguar
      have hle := hstar_IRCP.2 i ν c hguar
      simp only [expU, pureDist, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, u', transformedGame, Function.update_eq_self, sub_self] at hle
      exact hle
    have hstar_CCE : pureDist aStar ∈ CCE u' := by
      refine ⟨hpure_dist, fun i b => ?_⟩
      simp only [devU, expU, pureDist, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, u', transformedGame, Function.update_eq_self, sub_self,
        Function.update_idem]
      by_contra hgt
      push Not at hgt
      set a' := Function.update aStar i b
      have ha'_ne : a' ≠ aStar := by
        intro heq; rw [heq, sub_self] at hgt; linarith
      have ha'_IRCP : pureDist a' ∈ IRCP u' := by
        refine ⟨⟨fun x => by simp only [pureDist]; split_ifs <;> norm_num, by simp [pureDist]⟩, ?_⟩
        intro j ν c hguar
        have hc0 := hmax0 j ν c hguar
        have hexp' : expU u' (pureDist a') j = u' j a' := by simp [expU, pureDist]
        rw [hexp']
        by_cases hj : j = i
        · subst hj
          dsimp only [u', transformedGame]
          have hupd : Function.update a' j (aStar j) = aStar := by
            simp [a', Function.update_idem, Function.update_eq_self]
          rw [hupd]; linarith
        · have hupd : Function.update a' j (aStar j) = a' := by
            ext k
            by_cases hk : k = j
            · subst hk; simp [a', Function.update_of_ne hj]
            · simp [Function.update_of_ne hk]
          dsimp only [u', transformedGame]
          rw [hupd, sub_self]; exact hc0
      rw [hIRCP, Set.mem_singleton_iff] at ha'_IRCP
      have hval := congr_fun ha'_IRCP a'
      simp [pureDist, ha'_ne] at hval
    ext μ
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hμ
      have hmem : μ ∈ IRCP u' := hCCE_sub_IRCP hμ
      rwa [hIRCP, Set.mem_singleton_iff] at hmem
    · rintro rfl; exact hstar_CCE

end DelegUnique

