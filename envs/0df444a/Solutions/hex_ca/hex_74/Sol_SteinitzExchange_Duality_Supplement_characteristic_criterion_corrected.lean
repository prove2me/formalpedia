-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.characteristic_criterion_corrected
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:50:26.525751+00:00
-- url     : https://prove2.me/submissions/ea8976b5-ebad-4bdf-b3b6-4531135f6773

import Mathlib
import Definitions.hex_07.hex_19.Def_SteinitzExchange_Duality_IntegralBaseSet
import Definitions.hex_66.hex_ca.Def_SteinitzExchange_Duality_Exchange
import Definitions.hex_c8.hex_dd.Def_SteinitzExchange_Duality_Conjugate
import Definitions.hex_c0.hex_55.Def_SteinitzExchange_LocalSupermod_Matroidal
import Definitions.hex_13.hex_ff.Def_SteinitzExchange_LocalSupermod_Localization

open SteinitzExchange
open SteinitzExchange.Duality
set_option maxHeartbeats 0

/-- Theorem 5.4 (corrected): its two conjugate conditions cannot see values
strictly below the concave envelope. Restore equality with that envelope on B.
The forward equality is Lemma 4.5; the reverse follows from the integral
maximizer criterion of Theorem 4.4 and the local description (5.12).
The support minimum describes the characteristic cone by (5.7), p. 291. -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (B : Finset (V → ℤ)) (hB : B.Nonempty)
    (hhole : ∀ x : V → ℤ, x ∈ B ↔ toReal x ∈ hull B) (ω : (V → ℤ) → ℝ) :
    SatisfiesEXC B ω ↔
      (∀ x ∈ B, ω x = concaveClosure B ω (toReal x)) ∧
      SteinitzExchange.LocalSupermod.IsMatroidal
        (SteinitzExchange.LocalSupermod.supportMin B) ∧
      (∀ p₀ : V → ℝ, SteinitzExchange.LocalSupermod.IsMatroidal
        (SteinitzExchange.LocalSupermod.localization (concaveConj B ω) p₀)) := by
          (
          classical
          have gface : ∀ (A : Finset (V → ℤ)) (hA : A.Nonempty)
              (hC2 : SteinitzExchange.LocalSupermod.SatisfiesC2 (SteinitzExchange.LocalSupermod.supportMin A))
              (z : V → ℤ)
              (hz : ∀ X : Finset V, SteinitzExchange.LocalSupermod.supportMin A
                (SteinitzExchange.LocalSupermod.charVec X) ≤ ((∑ v ∈ X, z v : ℤ) : ℝ))
              (hzV : ((∑ v, z v : ℤ) : ℝ) ≤ SteinitzExchange.LocalSupermod.supportMin A
                (SteinitzExchange.LocalSupermod.charVec Finset.univ)),
              toReal z ∈ convexHull ℝ (toReal '' (A : Set (V → ℤ))) := by
            intro A hA hC2 z hz hzV
            have habel : ∀ (p : V → ℝ) (σ : Fin (Fintype.card V) ≃ V) (b : V → ℝ),
                ∑ v, p v * b v = ∑ j : Fin (Fintype.card V),
                (p (σ j) - (if hj : (j : ℕ) + 1 < Fintype.card V then p (σ ⟨(j : ℕ) + 1, hj⟩) else 0)) *
                  ∑ v ∈ Finset.univ.filter (fun v => σ.symm v ≤ j), b v := by
              intro p σ b
              set f : ℕ → ℝ := fun k => if h : k < (Fintype.card V) then p (σ ⟨k, h⟩) else 0 with hf
              have hc : ∀ j : Fin (Fintype.card V), (p (σ j) - (if hj : (j : ℕ) + 1 < (Fintype.card V) then p (σ ⟨(j : ℕ) + 1, hj⟩) else 0))
                  = f j - f (j + 1) := by
                intro j
                simp only [hf, dif_pos j.2]
              have hinner : ∀ j : Fin (Fintype.card V), ∑ v ∈ Finset.univ.filter (fun v => σ.symm v ≤ j), b v =
                  ∑ i : Fin (Fintype.card V), if i ≤ j then b (σ i) else 0 := by
                intro j
                rw [Finset.sum_filter]
                rw [← Equiv.sum_comp σ]
                simp
              have htel : ∀ i : ℕ, ∀ m : ℕ, ∑ k ∈ Finset.range m, (if i ≤ k then f k - f (k + 1) else 0) =
                  if i < m then f i - f m else 0 := by
                intro i m
                induction m with
                | zero => simp
                | succ m ih =>
                  rw [Finset.sum_range_succ, ih]
                  rcases lt_trichotomy i m with h | h | h
                  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]; ring
                  · subst h; simp
                  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
              have hfn : f (Fintype.card V) = 0 := by simp [hf]
              simp_rw [hc, hinner, Finset.mul_sum]
              rw [Finset.sum_comm]
              rw [← Equiv.sum_comp σ]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              have : ∑ j : Fin (Fintype.card V), (f j - f (j + 1)) * (if i ≤ j then b (σ i) else 0) =
                  (∑ k ∈ Finset.range (Fintype.card V), (if (i : ℕ) ≤ k then f k - f (k + 1) else 0)) * b (σ i) := by
                rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun k => (if (i : ℕ) ≤ k then f k - f (k + 1) else 0) * b (σ i))]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                by_cases h : i ≤ j
                · rw [if_pos h, if_pos (by exact_mod_cast h)]
                · rw [if_neg h, if_neg (by exact_mod_cast h)]; simp
              rw [this, htel, if_pos i.2, hfn]
              simp [hf, dif_pos i.2]
            have hchar : ∀ (X : Finset V) (y : V → ℤ), ∑ v, SteinitzExchange.LocalSupermod.charVec X v * (y v : ℝ)
                = ((∑ v ∈ X, y v : ℤ) : ℝ) := by
              intro X y
              simp [SteinitzExchange.LocalSupermod.charVec, ite_mul, Finset.sum_ite_mem]
            have hlast : ∀ (σ : Fin (Fintype.card V) ≃ V) (j : Fin (Fintype.card V)),
                ¬ ((j : ℕ) + 1 < Fintype.card V) →
                Finset.univ.filter (fun v => σ.symm v ≤ j) = Finset.univ := by
              intro σ j hj
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              rw [Fin.le_def]
              have := (σ.symm v).2
              omega
            have key : ∀ q : V → ℝ, SteinitzExchange.LocalSupermod.supportMin A q ≤
                ∑ v, q v * (z v : ℝ) := by
              intro q
              set e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm with he
              set f : Fin (Fintype.card V) → ℝ := fun i => -q (e i) with hf
              set σ : Fin (Fintype.card V) ≃ V := (Tuple.sort f).trans e with hσ
              have hanti : Antitone (q ∘ σ) := by
                intro a b hab
                have := Tuple.monotone_sort f hab
                simp only [Function.comp, hf] at this
                simp only [Function.comp, hσ, Equiv.trans_apply]
                linarith
              rw [hC2 q σ hanti, habel q σ (fun v => (z v : ℝ))]
              apply Finset.sum_le_sum
              intro j _
              by_cases hj : (j : ℕ) + 1 < Fintype.card V
              · rw [dif_pos hj]
                apply mul_le_mul_of_nonneg_left _ _
                · have := hz (Finset.univ.filter (fun v => σ.symm v ≤ j))
                  exact_mod_cast this
                · have := hanti (show j ≤ ⟨(j : ℕ) + 1, hj⟩ from Fin.le_def.mpr (by simp))
                  simp only [Function.comp] at this
                  linarith
              · rw [hlast σ j hj]
                have h1 := hz Finset.univ
                have : SteinitzExchange.LocalSupermod.supportMin A
                    (SteinitzExchange.LocalSupermod.charVec Finset.univ) = ∑ v, (z v : ℝ) := by
                  have h2 : ((∑ v, z v : ℤ) : ℝ) = ∑ v, (z v : ℝ) := by push_cast; rfl
                  rw [← h2]; exact le_antisymm h1 hzV
                rw [this]
            by_contra hnot
            have hcomp : IsCompact (convexHull ℝ (toReal '' (A : Set (V → ℤ)))) :=
              ((A.finite_toSet).image _).isCompact_convexHull (𝕜 := ℝ)
            obtain ⟨f, u, hfz, hfb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
              hcomp.isClosed hnot
            set q : V → ℝ := fun v => f (Pi.single v 1) with hq
            have hrep : ∀ b : V → ℝ, f b = ∑ v, q v * b v := by
              intro b
              conv_lhs => rw [← Finset.univ_sum_single b]
              rw [map_sum]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              rw [show (Pi.single v (b v) : V → ℝ) = b v • Pi.single v 1 by
                ext w; simp [Pi.single_apply]]
              rw [map_smul, smul_eq_mul, hq, mul_comm]
            have hk := key q
            have : Nonempty (A : Set (V → ℤ)) := ⟨⟨hA.choose, hA.choose_spec⟩⟩
            have hge : u ≤ SteinitzExchange.LocalSupermod.supportMin A q := by
              unfold SteinitzExchange.LocalSupermod.supportMin
              refine le_ciInf (fun a => ?_)
              have := hfb (toReal a.1) (subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩)
              rw [hrep] at this
              exact this.le
            have hz' := hfz
            rw [hrep] at hz'
            have : ∑ v, q v * toReal z v = ∑ v, q v * (z v : ℝ) := rfl
            linarith

          have lp_face : ∀ (B : Finset (V → ℤ)) (ω : (V → ℤ) → ℝ) (c : V → ℝ)
              (hc : c ∈ convexHull ℝ (toReal '' (B : Set (V → ℤ)))),
              ∃ p₀ : V → ℝ, ∃ K : ℝ, (∀ b ∈ B, ω b - pairing p₀ (toReal b) ≤ K) ∧
                ∃ μ : (V → ℤ) → ℝ, (∀ b ∈ B, 0 ≤ μ b) ∧ (∑ b ∈ B, μ b = 1) ∧
                  (∑ b ∈ B, μ b • toReal b = c) ∧
                  ∀ b ∈ B, 0 < μ b → ω b - pairing p₀ (toReal b) = K := by
            intro B ω c hc
            classical
            -- closedness of finitely generated cones
            have hcone : ∀ (g : (V → ℤ) → (V → ℝ) × ℝ) (n : ℕ) (S : Finset (V → ℤ)), S.card = n →
                IsClosed {x : (V → ℝ) × ℝ | ∃ t : (V → ℤ) → ℝ, (∀ i ∈ S, 0 ≤ t i) ∧
                  ∑ i ∈ S, t i • g i = x} := by
              intro g n
              induction n using Nat.strong_induction_on with
              | _ n ih =>
              intro S hS
              by_cases hind : ∀ μ : (V → ℤ) → ℝ, ∑ i ∈ S, μ i • g i = 0 → ∀ i ∈ S, μ i = 0
              · let L : (S → ℝ) →ₗ[ℝ] (V → ℝ) × ℝ :=
                  { toFun := fun t => ∑ i : S, t i • g i
                    map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib]
                    map_smul' := by intro r a; simp [Finset.smul_sum, smul_smul] }
                have hker : LinearMap.ker L = ⊥ := by
                  rw [LinearMap.ker_eq_bot']
                  intro t ht
                  have h0 := hind (fun i => if h : i ∈ S then t ⟨i, h⟩ else 0) (by
                    rw [← Finset.sum_coe_sort S]
                    have : (∑ i : S, t i • g i) = 0 := ht
                    rw [← this]
                    refine Finset.sum_congr rfl (fun i _ => by simp [i.2]))
                  funext i
                  have := h0 i i.2
                  simpa using this
                have hemb := LinearMap.isClosedEmbedding_of_injective hker
                have hset : {x : (V → ℝ) × ℝ | ∃ t : (V → ℤ) → ℝ, (∀ i ∈ S, 0 ≤ t i) ∧
                    ∑ i ∈ S, t i • g i = x} = L '' {t | ∀ i, 0 ≤ t i} := by
                  ext x; constructor
                  · rintro ⟨t, ht0, rfl⟩
                    refine ⟨fun i => t i, fun i => ht0 i i.2, ?_⟩
                    show ∑ i : S, t i • g i = _
                    exact Finset.sum_coe_sort S (fun i => t i • g i)
                  · rintro ⟨t, ht0, rfl⟩
                    refine ⟨fun i => if h : i ∈ S then t ⟨i, h⟩ else 0,
                      fun i hi => by simp only [hi, dite_true]; exact ht0 _, ?_⟩
                    show _ = ∑ i : S, t i • g i
                    rw [← Finset.sum_coe_sort S]
                    refine Finset.sum_congr rfl (fun i _ => by simp [i.2])
                rw [hset]
                apply hemb.isClosedMap
                have : {t : S → ℝ | ∀ i, 0 ≤ t i} = ⋂ i, {t | 0 ≤ t i} := by ext; simp
                rw [this]
                exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
              · push Not at hind
                obtain ⟨μ0, hμ0, i0, hi0, hne⟩ := hind
                obtain ⟨μ, hμ, j0, hj0, hpos⟩ : ∃ μ : (V → ℤ) → ℝ, ∑ i ∈ S, μ i • g i = 0 ∧
                    ∃ j ∈ S, 0 < μ j := by
                  rcases lt_or_gt_of_ne hne with h | h
                  · refine ⟨fun i => -μ0 i, ?_, i0, hi0, by linarith⟩
                    simp [neg_smul, Finset.sum_neg_distrib, hμ0]
                  · exact ⟨μ0, hμ0, i0, hi0, h⟩
                have hset : {x : (V → ℝ) × ℝ | ∃ t : (V → ℤ) → ℝ, (∀ i ∈ S, 0 ≤ t i) ∧
                    ∑ i ∈ S, t i • g i = x} =
                    ⋃ j ∈ S.filter (fun j => 0 < μ j), {x | ∃ t : (V → ℤ) → ℝ,
                      (∀ i ∈ S.erase j, 0 ≤ t i) ∧ ∑ i ∈ S.erase j, t i • g i = x} := by
                  ext x
                  simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
                  constructor
                  · rintro ⟨t, ht0, rfl⟩
                    obtain ⟨j, hj, hjmin⟩ := (S.filter (fun j => 0 < μ j)).exists_min_image
                      (fun i => t i / μ i) ⟨j0, Finset.mem_filter.mpr ⟨hj0, hpos⟩⟩
                    have hj' := Finset.mem_filter.mp hj
                    set τ := t j / μ j with hτdef
                    refine ⟨j, hj, fun i => t i - τ * μ i, ?_, ?_⟩
                    · intro i hi
                      have hiS := Finset.mem_of_mem_erase hi
                      have hτ : 0 ≤ τ := div_nonneg (ht0 j hj'.1) hj'.2.le
                      by_cases hμi : 0 < μ i
                      · have := hjmin i (Finset.mem_filter.mpr ⟨hiS, hμi⟩)
                        rw [le_div_iff₀ hμi] at this
                        simp only; linarith
                      · push Not at hμi
                        have := ht0 i hiS
                        simp only; nlinarith
                    · have e : ∑ i ∈ S, (t i - τ * μ i) • g i = ∑ i ∈ S, t i • g i := by
                        simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hμ,
                          smul_zero, sub_zero]
                      rw [← e, ← Finset.add_sum_erase S _ hj'.1]
                      have : (t j - τ * μ j) = 0 := by
                        rw [hτdef, div_mul_cancel₀ (t j) hj'.2.ne', sub_self]
                      simp only [this, zero_smul, zero_add]
                  · rintro ⟨j, hj, t, ht0, rfl⟩
                    have hjS := (Finset.mem_filter.mp hj).1
                    refine ⟨Function.update t j 0, ?_, ?_⟩
                    · intro i hi
                      by_cases hij : i = j
                      · subst hij; simp
                      · rw [Function.update_of_ne hij]; exact ht0 i (Finset.mem_erase.mpr ⟨hij, hi⟩)
                    · rw [← Finset.add_sum_erase S _ hjS]
                      simp only [Function.update_self, zero_smul, zero_add]
                      refine Finset.sum_congr rfl (fun i hi => ?_)
                      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
                rw [hset]
                refine isClosed_biUnion_finset (fun j hj => ?_)
                have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
                have hcard := Finset.card_pos.mpr ⟨j, hjS⟩
                exact ih (S.erase j).card (by rw [Finset.card_erase_of_mem hjS]; omega) _ rfl
            have htinj : Function.Injective (toReal : (V → ℤ) → V → ℝ) := by
              intro a b h; funext v; have := congrFun h v; simp only [toReal] at this; exact_mod_cast this
            -- feasible set
            set F : Set ((V → ℤ) → ℝ) := {μ | (∀ b, (b ∈ B → 0 ≤ μ b) ∧ (b ∉ B → μ b = 0)) ∧
                (∑ b ∈ B, μ b = 1 ∧ ∑ b ∈ B, μ b • toReal b = c)} with hF
            have hFne : F.Nonempty := by
              rw [← Finset.coe_image] at hc
              obtain ⟨w, hw0, hw1, hwc⟩ := Finset.mem_convexHull'.mp hc
              refine ⟨fun b => if b ∈ B then w (toReal b) else 0, fun b => ⟨fun hb => ?_, fun hb => ?_⟩, ?_, ?_⟩
              · simp only [hb, if_true]; exact hw0 _ (Finset.mem_image_of_mem _ hb)
              · simp [hb]
              · rw [← hw1, Finset.sum_image (fun x _ y _ h => htinj h)]
                exact Finset.sum_congr rfl (fun b hb => by simp [hb])
              · rw [← hwc, Finset.sum_image (fun x _ y _ h => htinj h)]
                exact Finset.sum_congr rfl (fun b hb => by simp [hb])
            have hFcl : IsClosed F := by
              have h1 : IsClosed {μ : (V → ℤ) → ℝ | ∀ b, (b ∈ B → 0 ≤ μ b) ∧ (b ∉ B → μ b = 0)} := by
                simp only [Set.setOf_forall]
                refine isClosed_iInter (fun b => ?_)
                by_cases hb : b ∈ B
                · simp only [hb, not_true_eq_false, IsEmpty.forall_iff, and_true, forall_const]
                  exact isClosed_le continuous_const (continuous_apply b)
                · simp only [hb, IsEmpty.forall_iff, true_and, not_false_eq_true, forall_const]
                  exact isClosed_eq (continuous_apply b) continuous_const
              have h2 : IsClosed {μ : (V → ℤ) → ℝ | ∑ b ∈ B, μ b = 1} :=
                isClosed_eq (continuous_finset_sum _ (fun b _ => continuous_apply b)) continuous_const
              have h3 : IsClosed {μ : (V → ℤ) → ℝ | ∑ b ∈ B, μ b • toReal b = c} :=
                isClosed_eq (continuous_finset_sum _ (fun b _ => (continuous_apply b).smul continuous_const))
                  continuous_const
              exact h1.inter (h2.inter h3)
            have hFcpt : IsCompact F := by
              have hK : IsCompact (Set.pi Set.univ
                  (fun b : V → ℤ => if b ∈ B then Set.Icc (0:ℝ) 1 else {0})) :=
                isCompact_univ_pi (fun b => by split_ifs; exacts [isCompact_Icc, isCompact_singleton])
              refine hK.of_isClosed_subset hFcl ?_
              rintro μ ⟨hμ0, hμ1, -⟩ b -
              by_cases hb : b ∈ B
              · simp only [hb, if_true]
                refine ⟨(hμ0 b).1 hb, ?_⟩
                rw [← hμ1]
                exact Finset.single_le_sum (fun i hi => (hμ0 i).1 hi) hb
              · simp only [hb, if_false, Set.mem_singleton_iff]; exact (hμ0 b).2 hb
            obtain ⟨μs, hμsF, hmax⟩ := hFcpt.exists_isMaxOn hFne
              (continuous_finset_sum B (fun b _ => (continuous_apply b).mul continuous_const)
                : Continuous fun μ : (V → ℤ) → ℝ => ∑ b ∈ B, μ b * ω b).continuousOn
            set M := ∑ b ∈ B, μs b * ω b with hM
            obtain ⟨hμs0, hμs1, hμsc⟩ := hμsF
            -- the cone
            set g : (V → ℤ) → (V → ℝ) × ℝ := fun b => (toReal b - c, ω b - M) with hg
            set C := {x : (V → ℝ) × ℝ | ∃ t : (V → ℤ) → ℝ, (∀ i ∈ B, 0 ≤ t i) ∧
                  ∑ i ∈ B, t i • g i = x} with hC
            have hCcl : IsClosed C := hcone g _ B rfl
            have hCconv : Convex ℝ C := by
              rintro x ⟨t, ht0, rfl⟩ y ⟨t', ht0', rfl⟩ a b ha hb _
              refine ⟨fun i => a * t i + b * t' i, fun i hi => by
                have := ht0 i hi; have := ht0' i hi; positivity, ?_⟩
              simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
            have hnot : ((0 : V → ℝ), (1 : ℝ)) ∉ C := by
              rintro ⟨t, ht0, ht⟩
              have e1 : ∑ i ∈ B, t i • (toReal i - c) = 0 := by
                have := congrArg Prod.fst ht; simpa [Prod.fst_sum, hg] using this
              have e2 : ∑ i ∈ B, t i * (ω i - M) = 1 := by
                have := congrArg Prod.snd ht; simpa [Prod.snd_sum, hg] using this
              set s := ∑ i ∈ B, t i with hs
              have hs0 : 0 ≤ s := Finset.sum_nonneg ht0
              rcases hs0.lt_or_eq with hspos | hs0
              · have hfeas : (fun b => if b ∈ B then t b / s else 0) ∈ F := by
                  refine ⟨fun b => ⟨fun hb => ?_, fun hb => by simp [hb]⟩, ?_, ?_⟩
                  · simp only [hb, if_true]; exact div_nonneg (ht0 b hb) hspos.le
                  · show ∑ b ∈ B, (if b ∈ B then t b / s else 0) = 1
                    rw [Finset.sum_ite_mem, Finset.inter_self, ← Finset.sum_div, ← hs, div_self hspos.ne']
                  · show ∑ b ∈ B, (if b ∈ B then t b / s else 0) • toReal b = c
                    simp only [ite_smul, zero_smul]
                    rw [Finset.sum_ite_mem, Finset.inter_self]
                    have : ∑ i ∈ B, t i • toReal i = s • c := by
                      have := e1
                      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at this
                      rw [hs]; exact sub_eq_zero.mp this
                    calc ∑ b ∈ B, (t b / s) • toReal b = s⁻¹ • ∑ i ∈ B, t i • toReal i := by
                          rw [Finset.smul_sum]; refine Finset.sum_congr rfl (fun b _ => ?_)
                          rw [smul_smul, div_eq_inv_mul]
                      _ = c := by rw [this, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
                have hle : ∑ i ∈ B, (if i ∈ B then t i / s else 0) * ω i ≤ M := hmax hfeas
                simp only [ite_mul, zero_mul] at hle
                rw [Finset.sum_ite_mem, Finset.inter_self] at hle
                have : ∑ b ∈ B, t b / s * ω b = M + 1 / s := by
                  have e2' : ∑ i ∈ B, t i * ω i = 1 + M * s := by
                    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at e2
                    rw [hs, mul_comm M]; linarith
                  rw [Finset.sum_congr rfl (fun b _ => by rw [div_mul_eq_mul_div]), ← Finset.sum_div, e2']
                  field_simp
                  ring
                rw [this] at hle
                have : 0 < 1 / s := by positivity
                linarith
              · have hz : ∀ i ∈ B, t i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ht0).mp hs0.symm
                rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])] at e2
                exact zero_ne_one e2
            obtain ⟨f, u, hfC, hfu⟩ := geometric_hahn_banach_closed_point hCconv hCcl hnot
            have hu0 : 0 < u := by
              have := hfC 0 ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
              simpa using this
            have hfg : ∀ b ∈ B, f (g b) ≤ 0 := by
              intro b hb
              by_contra hpos
              push Not at hpos
              set r := u / f (g b) + 1
              have hr : 0 ≤ r := by positivity
              have hmemr : r • g b ∈ C := ⟨fun i => if i = b then r else 0,
                fun i _ => by show 0 ≤ (if i = b then r else 0); split_ifs <;> simp [hr], by
                  rw [Finset.sum_eq_single b (fun i _ hib => by simp [hib]) (fun h => absurd hb h)]; simp⟩
              have := hfC _ hmemr
              rw [map_smul, smul_eq_mul] at this
              have h2 : r * f (g b) = u + f (g b) := by
                simp only [r]; field_simp
              linarith
            set s := f ((0 : V → ℝ), (1 : ℝ)) with hsdef
            have hs : 0 < s := by linarith
            set φ : (V → ℝ) →ₗ[ℝ] ℝ := (f : (V → ℝ) × ℝ →L[ℝ] ℝ).toLinearMap.comp
              (LinearMap.inl ℝ (V → ℝ) ℝ) with hφ
            have hfdec : ∀ (w : V → ℝ) (r : ℝ), f (w, r) = φ w + r * s := by
              intro w r
              have : ((w, r) : (V → ℝ) × ℝ) = (w, 0) + r • ((0 : V → ℝ), (1 : ℝ)) := by
                ext <;> simp
              rw [this, map_add, map_smul, smul_eq_mul]
              rfl
            set q : V → ℝ := fun v => φ (fun j => if v = j then 1 else 0) with hq
            have hφq : ∀ w : V → ℝ, φ w = ∑ v, w v * q v := by
              intro w
              rw [LinearMap.pi_apply_eq_sum_univ φ w]
              rfl
            set p₀ : V → ℝ := fun v => - q v / s with hp₀
            have hpair_sub : ∀ (b : V → ℝ), pairing p₀ b = - φ b / s := by
              intro b
              rw [hφq]; unfold pairing
              rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              simp only [hp₀]; ring
            have hineq : ∀ b ∈ B, ω b - pairing p₀ (toReal b) ≤ M - pairing p₀ c := by
              intro b hb
              have h := hfg b hb
              rw [hg] at h
              simp only at h
              rw [hfdec, map_sub] at h
              rw [hpair_sub, hpair_sub]
              have : ω b - M ≤ (-φ (toReal b) + φ c) / s := by
                rw [le_div_iff₀ hs]; nlinarith
              have e : -φ (toReal b) / s - -φ c / s = (-φ (toReal b) + φ c) / s := by ring
              linarith
            refine ⟨p₀, M - pairing p₀ c, hineq, μs, fun b hb => (hμs0 b).1 hb, hμs1, hμsc, ?_⟩
            -- complementary slackness
            have hlin : ∑ b ∈ B, μs b * pairing p₀ (toReal b) = pairing p₀ c := by
              rw [← hμsc]; unfold pairing
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              rw [Finset.sum_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              simp only [Pi.smul_apply, smul_eq_mul]; ring
            have hsum0 : ∑ b ∈ B, μs b * ((M - pairing p₀ c) - (ω b - pairing p₀ (toReal b))) = 0 := by
              have hh : ∀ b, μs b * ((M - pairing p₀ c) - (ω b - pairing p₀ (toReal b))) =
                  μs b * (M - pairing p₀ c) - μs b * ω b + μs b * pairing p₀ (toReal b) := by
                intro b; ring
              rw [Finset.sum_congr rfl (fun b _ => hh b), Finset.sum_add_distrib, Finset.sum_sub_distrib,
                ← Finset.sum_mul, hμs1, hlin, ← hM]
              ring
            have hnn : ∀ b ∈ B, 0 ≤ μs b * ((M - pairing p₀ c) - (ω b - pairing p₀ (toReal b))) :=
              fun b hb => mul_nonneg ((hμs0 b).1 hb) (by linarith [hineq b hb])
            intro b hb hμb
            have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 b hb
            rcases mul_eq_zero.mp this with h | h
            · linarith
            · linarith

          have b1minus : ∀ (A : Finset (V → ℤ)) (hA : A.Nonempty)
              (hC1 : SteinitzExchange.LocalSupermod.SatisfiesC1 (SteinitzExchange.LocalSupermod.supportMin A))
              (hsum : ∀ a ∈ A, ∀ b ∈ A, ∑ v, a v = ∑ v, b v)
              (hmem : ∀ z : V → ℤ, (∀ X : Finset V, SteinitzExchange.LocalSupermod.supportMin A
                (SteinitzExchange.LocalSupermod.charVec X) ≤ ((∑ v ∈ X, z v : ℤ) : ℝ)) →
                ((∑ v, z v : ℤ) : ℝ) ≤ SteinitzExchange.LocalSupermod.supportMin A
                  (SteinitzExchange.LocalSupermod.charVec Finset.univ) → z ∈ A)
              (x y : V → ℤ) (hx : x ∈ A) (hy : y ∈ A) (u : V) (hu : 0 < (x - y) u),
              ∃ v : V, (x - y) v < 0 ∧ y + chi u - chi v ∈ A := by
            intro A hA hC1 hsum hmem x y hx hy u hu
            classical
            have : Nonempty (A : Set (V → ℤ)) := ⟨⟨hA.choose, hA.choose_spec⟩⟩
            have hchar : ∀ (X : Finset V) (b : V → ℤ),
                SteinitzExchange.LocalSupermod.pairing (SteinitzExchange.LocalSupermod.charVec X)
                  (SteinitzExchange.LocalSupermod.toReal b) = ((∑ v ∈ X, b v : ℤ) : ℝ) := by
              intro X b
              simp [SteinitzExchange.LocalSupermod.pairing, SteinitzExchange.LocalSupermod.toReal,
                SteinitzExchange.LocalSupermod.charVec, ite_mul, Finset.sum_ite_mem]
            set g : Finset V → ℝ := fun X => SteinitzExchange.LocalSupermod.supportMin A
                (SteinitzExchange.LocalSupermod.charVec X) with hg
            have hle : ∀ X, ∀ b ∈ A, g X ≤ ((∑ v ∈ X, b v : ℤ) : ℝ) := by
              intro X b hb
              simp only [hg, SteinitzExchange.LocalSupermod.supportMin]
              rw [← hchar X b]
              exact ciInf_le (Set.finite_range _).bddBelow (⟨b, hb⟩ : (A : Set (V → ℤ)))
            have hatt : ∀ X, ∃ a ∈ A, g X = ((∑ v ∈ X, a v : ℤ) : ℝ) := by
              intro X
              obtain ⟨a, ha, hamin⟩ := A.exists_min_image (fun b => ∑ v ∈ X, b v) hA
              refine ⟨a, ha, le_antisymm (hle X a ha) ?_⟩
              simp only [hg, SteinitzExchange.LocalSupermod.supportMin]
              refine le_ciInf (fun b => ?_)
              rw [hchar]
              exact_mod_cast hamin b.1 b.2
            have hunion : ∀ X Y : Finset V, g X = ((∑ v ∈ X, y v : ℤ) : ℝ) →
                g Y = ((∑ v ∈ Y, y v : ℤ) : ℝ) → g (X ∪ Y) = ((∑ v ∈ X ∪ Y, y v : ℤ) : ℝ) := by
              intro X Y hX hY
              have h1 : g X + g Y ≤ g (X ∪ Y) + g (X ∩ Y) := hC1 X Y
              have h2 := hle (X ∪ Y) y hy
              have h3 := hle (X ∩ Y) y hy
              have h4 := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := y)
              have h5 : ((∑ v ∈ X ∪ Y, y v : ℤ) : ℝ) + ((∑ v ∈ X ∩ Y, y v : ℤ) : ℝ) =
                  ((∑ v ∈ X, y v : ℤ) : ℝ) + ((∑ v ∈ Y, y v : ℤ) : ℝ) := by exact_mod_cast h4
              exact le_antisymm h2 (by linarith)
            have hempty : g ∅ = ((∑ v ∈ (∅ : Finset V), y v : ℤ) : ℝ) := by
              obtain ⟨a, -, ha⟩ := hatt ∅
              rw [ha]; simp
            set S := (Finset.univ : Finset (Finset V)).filter
              (fun X => g X = ((∑ v ∈ X, y v : ℤ) : ℝ) ∧ u ∉ X) with hS
            obtain ⟨T, hTS, hTmax⟩ := S.exists_max_image Finset.card
              ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hempty, Finset.notMem_empty u⟩⟩
            obtain ⟨-, hTt, huT⟩ := Finset.mem_filter.mp hTS
            have hsubT : ∀ Y : Finset V, g Y = ((∑ v ∈ Y, y v : ℤ) : ℝ) → u ∉ Y → Y ⊆ T := by
              intro Y hYt huY
              by_contra hne
              have hmemU : T ∪ Y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunion T Y hTt hYt,
                by simp [huT, huY]⟩
              have hlt : T.card < (T ∪ Y).card := by
                apply Finset.card_lt_card
                refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h => hne ?_⟩
                rw [h]; exact Finset.subset_union_right
              have := hTmax _ hmemU
              omega
            -- find v
            have hxT : ∑ w ∈ T, y w ≤ ∑ w ∈ T, x w := by
              have := hle T x hx
              rw [hTt] at this
              exact_mod_cast this
            have hsxy : ∑ w, x w = ∑ w, y w := hsum x hx y hy
            obtain ⟨v, hvT, hv⟩ : ∃ v, v ∉ T ∧ (x - y) v < 0 := by
              by_contra hno
              push Not at hno
              have hnn : ∀ w ∈ Tᶜ, 0 ≤ (x - y) w := fun w hw => hno w (Finset.mem_compl.mp hw)
              have hle1 : (x - y) u ≤ ∑ w ∈ Tᶜ, (x - y) w :=
                Finset.single_le_sum hnn (Finset.mem_compl.mpr huT)
              have hsplit := Finset.sum_add_sum_compl T (fun w => (x - y) w)
              have htot : ∑ w, (x - y) w = 0 := by
                simp only [Pi.sub_apply, Finset.sum_sub_distrib]; omega
              have hT' : 0 ≤ ∑ w ∈ T, (x - y) w := by
                simp only [Pi.sub_apply, Finset.sum_sub_distrib]; omega
              omega
            have hzX : ∀ X : Finset V, ((∑ w ∈ X, (y + chi u - chi v) w : ℤ) : ℝ) =
                ((∑ w ∈ X, y w : ℤ) : ℝ) + (if u ∈ X then 1 else 0) - (if v ∈ X then 1 else 0) := by
              intro X
              have : ∑ w ∈ X, (y + chi u - chi v) w =
                  ∑ w ∈ X, y w + (if u ∈ X then 1 else 0) - (if v ∈ X then 1 else 0) := by
                simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, chi,
                  Finset.sum_pi_single']
              rw [this]
              split_ifs <;> push_cast <;> ring
            refine ⟨v, hv, hmem _ ?_ ?_⟩
            · intro X
              rw [hzX]
              have hy' := hle X y hy
              by_cases hvX : v ∈ X
              · by_cases huX : u ∈ X
                · rw [if_pos huX, if_pos hvX]; linarith
                · rw [if_neg huX, if_pos hvX]
                  by_contra hcon
                  push Not at hcon
                  obtain ⟨a, ha, hga⟩ := hatt X
                  have hk1 : ((∑ w ∈ X, y w : ℤ) : ℝ) - 1 < ((∑ w ∈ X, a w : ℤ) : ℝ) := by
                    rw [← hga]; linarith
                  have hk2 : ((∑ w ∈ X, a w : ℤ) : ℝ) ≤ ((∑ w ∈ X, y w : ℤ) : ℝ) := by rw [← hga]; exact hy'
                  have hk1' : (∑ w ∈ X, y w) - 1 < ∑ w ∈ X, a w := by exact_mod_cast hk1
                  have hk2' : ∑ w ∈ X, a w ≤ ∑ w ∈ X, y w := by exact_mod_cast hk2
                  have heq : ∑ w ∈ X, a w = ∑ w ∈ X, y w := by omega
                  have htX : g X = ((∑ w ∈ X, y w : ℤ) : ℝ) := by rw [hga, heq]
                  exact hvT (hsubT X htX huX hvX)
              · rw [if_neg hvX]
                split_ifs <;> linarith
            · rw [hzX, if_pos (Finset.mem_univ u), if_pos (Finset.mem_univ v)]
              obtain ⟨a, ha, hga⟩ := hatt Finset.univ
              have hga' : SteinitzExchange.LocalSupermod.supportMin A
                  (SteinitzExchange.LocalSupermod.charVec Finset.univ) = ((∑ w, a w : ℤ) : ℝ) := hga
              rw [hga', hsum a ha y hy]
              simp

          have loc_comb : ∀ (A : Finset (V → ℤ)) (hA : A.Nonempty)
              (hC1 : SteinitzExchange.LocalSupermod.SatisfiesC1 (SteinitzExchange.LocalSupermod.supportMin A))
              (hmem : ∀ z : V → ℤ, (∀ X : Finset V, SteinitzExchange.LocalSupermod.supportMin A
                (SteinitzExchange.LocalSupermod.charVec X) ≤ ((∑ v ∈ X, z v : ℤ) : ℝ)) →
                ((∑ v, z v : ℤ) : ℝ) ≤ SteinitzExchange.LocalSupermod.supportMin A
                  (SteinitzExchange.LocalSupermod.charVec Finset.univ) → z ∈ A)
              (x : V → ℤ) (u0 u1 v0 v1 : V) (h00 : u0 ≠ v0) (h01 : u0 ≠ v1) (h10 : u1 ≠ v0)
              (h11 : u1 ≠ v1)
              (hsumV : SteinitzExchange.LocalSupermod.supportMin A
                  (SteinitzExchange.LocalSupermod.charVec Finset.univ) = ((∑ v, x v : ℤ) : ℝ))
              (hc : ∀ X : Finset V, SteinitzExchange.LocalSupermod.supportMin A
                  (SteinitzExchange.LocalSupermod.charVec X) ≤
                  (((∑ v ∈ X, x v : ℤ) : ℝ) + ((∑ v ∈ X, (x - chi u0 - chi u1 + chi v0 + chi v1) v : ℤ) : ℝ)) / 2),
              ∃ v : V, (v = v0 ∨ v = v1) ∧ x - chi u0 + chi v ∈ A ∧
                (x - chi u0 - chi u1 + chi v0 + chi v1) + chi u0 - chi v ∈ A := by
            intro A hA hC1 hmem x u0 u1 v0 v1 h00 h01 h10 h11 hsumV hc
            classical
            have : Nonempty (A : Set (V → ℤ)) := ⟨⟨hA.choose, hA.choose_spec⟩⟩
            have hchar : ∀ (X : Finset V) (y : V → ℤ), SteinitzExchange.LocalSupermod.pairing
                (SteinitzExchange.LocalSupermod.charVec X) (SteinitzExchange.LocalSupermod.toReal y) =
                  ((∑ v ∈ X, y v : ℤ) : ℝ) := by
              intro X y
              simp [SteinitzExchange.LocalSupermod.pairing, SteinitzExchange.LocalSupermod.toReal,
                SteinitzExchange.LocalSupermod.charVec, ite_mul, Finset.sum_ite_mem]
            have hgint : ∀ X : Finset V, ∃ k : ℤ, SteinitzExchange.LocalSupermod.supportMin A
                (SteinitzExchange.LocalSupermod.charVec X) = k := by
              intro X
              obtain ⟨a, ha, hmin⟩ := A.exists_min_image (fun y => ∑ v ∈ X, y v) hA
              refine ⟨∑ v ∈ X, a v, ?_⟩
              unfold SteinitzExchange.LocalSupermod.supportMin
              apply le_antisymm
              · have := ciInf_le (Set.finite_range (fun y : (A : Set (V → ℤ)) =>
                  SteinitzExchange.LocalSupermod.pairing (SteinitzExchange.LocalSupermod.charVec X)
                    (SteinitzExchange.LocalSupermod.toReal (y : V → ℤ)))).bddBelow
                    (⟨a, ha⟩ : (A : Set (V → ℤ)))
                rw [hchar] at this
                exact this
              · apply le_ciInf
                intro y
                rw [hchar]
                exact_mod_cast hmin y.1 y.2
            choose k hk using hgint
            obtain ⟨I, hI⟩ : ∃ I : V → Finset V → ℤ, ∀ u X, I u X = if u ∈ X then 1 else 0 :=
              ⟨_, fun _ _ => rfl⟩
            have hsc : ∀ (X : Finset V) (u : V), ∑ v ∈ X, (chi u : V → ℤ) v = I u X := by
              intro X u
              rw [hI]
              simp [chi, Finset.sum_pi_single']
            have hind : ∀ (u : V) (X Y : Finset V), 0 ≤ I u X ∧ I u X ≤ 1 ∧ 0 ≤ I u Y ∧ I u Y ≤ 1 ∧
                I u (X ∩ Y) ≤ I u X ∧ I u (X ∩ Y) ≤ I u Y ∧ I u X + I u Y ≤ I u (X ∩ Y) + 1 ∧
                I u (X ∪ Y) + I u (X ∩ Y) = I u X + I u Y := by
              intro u X Y
              simp only [hI, Finset.mem_inter, Finset.mem_union]
              by_cases h1 : u ∈ X <;> by_cases h2 : u ∈ Y <;> simp [h1, h2]
            have hy : ∀ X : Finset V, ∑ v ∈ X, (x - chi u0 - chi u1 + chi v0 + chi v1) v =
                ∑ v ∈ X, x v - I u0 X - I u1 X + I v0 X + I v1 X := by
              intro X
              simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsc]
            have hz0 : ∀ X : Finset V, ∑ v ∈ X, (x - chi u0 + chi v0) v =
                ∑ v ∈ X, x v - I u0 X + I v0 X := by
              intro X
              simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsc]
            have hz1 : ∀ X : Finset V, ∑ v ∈ X, (x - chi u0 + chi v1) v =
                ∑ v ∈ X, x v - I u0 X + I v1 X := by
              intro X
              simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsc]
            have hz0' : ∀ X : Finset V,
                ∑ v ∈ X, ((x - chi u0 - chi u1 + chi v0 + chi v1) + chi u0 - chi v0) v =
                ∑ v ∈ X, x v - I u1 X + I v1 X := by
              intro X
              simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsc]
              ring
            have hz1' : ∀ X : Finset V,
                ∑ v ∈ X, ((x - chi u0 - chi u1 + chi v0 + chi v1) + chi u0 - chi v1) v =
                ∑ v ∈ X, x v - I u1 X + I v0 X := by
              intro X
              simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsc]
              ring
            have hkc : ∀ X : Finset V, 2 * k X ≤
                2 * ∑ v ∈ X, x v - I u0 X - I u1 X + I v0 X + I v1 X := by
              intro X
              have h := hc X
              rw [hk X, hy X] at h
              have h2 : (2 * k X : ℝ) ≤ ((2 * ∑ v ∈ X, x v - I u0 X - I u1 X + I v0 X + I v1 X : ℤ) : ℝ) := by
                push_cast at h ⊢
                linarith
              exact_mod_cast h2
            have hC1' : ∀ X Y : Finset V, k X + k Y ≤ k (X ∪ Y) + k (X ∩ Y) := by
              intro X Y
              have h := hC1 X Y
              simp only at h
              rw [hk, hk, hk, hk] at h
              exact_mod_cast h
            have key : (∀ X : Finset V, k X ≤ ∑ v ∈ X, x v - I u0 X + I v0 X ∧
                  k X ≤ ∑ v ∈ X, x v - I u1 X + I v1 X) ∨
                (∀ X : Finset V, k X ≤ ∑ v ∈ X, x v - I u0 X + I v1 X ∧
                  k X ≤ ∑ v ∈ X, x v - I u1 X + I v0 X) := by
              by_contra hcon
              rw [not_or] at hcon
              obtain ⟨h0, h1⟩ := hcon
              push Not at h0 h1
              obtain ⟨X0, hX0⟩ := h0
              obtain ⟨X1, hX1⟩ := h1
              have e0 := hkc X0
              have e1 := hkc X1
              have eU := hkc (X0 ∪ X1)
              have eI := hkc (X0 ∩ X1)
              have eC := hC1' X0 X1
              have eS := Finset.sum_union_inter (s₁ := X0) (s₂ := X1) (f := x)
              have i0 := hind u0 X0 X1
              have i1 := hind u1 X0 X1
              have i2 := hind v0 X0 X1
              have i3 := hind v1 X0 X1
              have h01 : ∀ (u : V) (X : Finset V), I u X = 0 ∨ I u X = 1 := by
                intro u X; rw [hI]; split_ifs <;> simp
              have hfin : (2 * k (X0 ∩ X1) = 2 * ∑ v ∈ X0 ∩ X1, x v - I u0 (X0 ∩ X1) - I u1 (X0 ∩ X1)
                  + I v0 (X0 ∩ X1) + I v1 (X0 ∩ X1)) := by
                by_cases a : k X0 ≤ ∑ v ∈ X0, x v - I u0 X0 + I v0 X0 <;>
                  by_cases b : k X1 ≤ ∑ v ∈ X1, x v - I u0 X1 + I v1 X1
                · have := hX0 a; have := hX1 b; omega
                · have := hX0 a; omega
                · have := hX1 b; omega
                · omega
              have hA0 : (I u0 X0 = 1 ∧ I v0 X0 = 0 ∧ I u1 X0 = 0 ∧ I v1 X0 = 1) ∨
                  (I u0 X0 = 0 ∧ I v0 X0 = 1 ∧ I u1 X0 = 1 ∧ I v1 X0 = 0) := by
                clear hfin eU eI eC eS e1 hX1
                by_cases a : k X0 ≤ ∑ v ∈ X0, x v - I u0 X0 + I v0 X0
                · have := hX0 a
                  rcases h01 u0 X0 with c1 | c1 <;> rcases h01 u1 X0 with c2 | c2 <;>
                    rcases h01 v0 X0 with c3 | c3 <;> rcases h01 v1 X0 with c4 | c4 <;> omega
                · rcases h01 u0 X0 with c1 | c1 <;> rcases h01 u1 X0 with c2 | c2 <;>
                    rcases h01 v0 X0 with c3 | c3 <;> rcases h01 v1 X0 with c4 | c4 <;> omega
              have hA1 : (I u0 X1 = 1 ∧ I v1 X1 = 0 ∧ I u1 X1 = 0 ∧ I v0 X1 = 1) ∨
                  (I u0 X1 = 0 ∧ I v1 X1 = 1 ∧ I u1 X1 = 1 ∧ I v0 X1 = 0) := by
                clear hfin eU eI eC eS e0 hX0
                by_cases b : k X1 ≤ ∑ v ∈ X1, x v - I u0 X1 + I v1 X1
                · have := hX1 b
                  rcases h01 u0 X1 with c1 | c1 <;> rcases h01 u1 X1 with c2 | c2 <;>
                    rcases h01 v0 X1 with c3 | c3 <;> rcases h01 v1 X1 with c4 | c4 <;> omega
                · rcases h01 u0 X1 with c1 | c1 <;> rcases h01 u1 X1 with c2 | c2 <;>
                    rcases h01 v0 X1 with c3 | c3 <;> rcases h01 v1 X1 with c4 | c4 <;> omega
              clear eU eI eC eS e0 e1 hX0 hX1
              rcases hA0 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ <;>
                rcases hA1 with ⟨c5, c6, c7, c8⟩ | ⟨c5, c6, c7, c8⟩ <;>
                · obtain ⟨-, -, -, -, a1, a2, a3, -⟩ := i0
                  obtain ⟨-, -, -, -, b1, b2, b3, -⟩ := i1
                  obtain ⟨-, -, -, -, d1, d2, d3, -⟩ := i2
                  obtain ⟨-, -, -, -, f1, f2, f3, -⟩ := i3
                  have g1 := h01 u0 (X0 ∩ X1)
                  have g2 := h01 u1 (X0 ∩ X1)
                  have g3 := h01 v0 (X0 ∩ X1)
                  have g4 := h01 v1 (X0 ∩ X1)
                  omega
            have hsumz : ∀ z : V → ℤ, (∑ v, z v = ∑ v, x v) →
                ((∑ v, z v : ℤ) : ℝ) ≤ SteinitzExchange.LocalSupermod.supportMin A
                  (SteinitzExchange.LocalSupermod.charVec Finset.univ) := by
              intro z hz
              rw [hsumV, hz]
            have hIu : ∀ u : V, I u Finset.univ = 1 := by intro u; rw [hI]; simp
            rcases key with h | h
            · refine ⟨v0, Or.inl rfl, ?_, ?_⟩
              · refine hmem _ (fun X => ?_) (hsumz _ ?_)
                · rw [hk X, hz0 X]; exact_mod_cast (h X).1
                · have := hz0 Finset.univ; rw [hIu, hIu] at this; simpa using this
              · refine hmem _ (fun X => ?_) (hsumz _ ?_)
                · rw [hk X, hz0' X]; exact_mod_cast (h X).2
                · have := hz0' Finset.univ; rw [hIu, hIu] at this; simpa using this
            · refine ⟨v1, Or.inr rfl, ?_, ?_⟩
              · refine hmem _ (fun X => ?_) (hsumz _ ?_)
                · rw [hk X, hz1 X]; exact_mod_cast (h X).1
                · have := hz1 Finset.univ; rw [hIu, hIu] at this; simpa using this
              · refine hmem _ (fun X => ?_) (hsumz _ ?_)
                · rw [hk X, hz1' X]; exact_mod_cast (h X).2
                · have := hz1' Finset.univ; rw [hIu, hIu] at this; simpa using this

          have loc_to_global : ∀ (B : Finset (V → ℤ)) (ω : (V → ℤ) → ℝ)
              (hsum : ∀ a ∈ B, ∀ b ∈ B, ∑ v, a v = ∑ v, b v)
              (hb1 : ∀ x ∈ B, ∀ y ∈ B, ∀ u : V, 0 < (x - y) u →
                ∃ v : V, (x - y) v < 0 ∧ y + chi u - chi v ∈ B)
              (hloc : ∀ x ∈ B, ∀ u0 u1 v0 v1 : V, u0 ≠ v0 → u0 ≠ v1 → u1 ≠ v0 → u1 ≠ v1 →
                x - chi u0 - chi u1 + chi v0 + chi v1 ∈ B →
                ∃ v : V, (v = v0 ∨ v = v1) ∧ x - chi u0 + chi v ∈ B ∧
                  (x - chi u0 - chi u1 + chi v0 + chi v1) + chi u0 - chi v ∈ B ∧
                  ω x + ω (x - chi u0 - chi u1 + chi v0 + chi v1) ≤
                    ω (x - chi u0 + chi v) + ω ((x - chi u0 - chi u1 + chi v0 + chi v1) + chi u0 - chi v)),
              SatisfiesEXC B ω := by
            intro B ω hsum hb1 hloc
            classical
            have chiapp : ∀ a i : V, (chi a : V → ℤ) i = if i = a then 1 else 0 := by
              intro a i; simp [chi, Pi.single_apply]
            have key : ∀ n : ℕ, ∀ x ∈ B, ∀ y ∈ B, ∑ v, (x v - y v).natAbs = n → ∀ us : V,
                0 < (x - y) us →
                ∃ v : V, (x - y) v < 0 ∧ x - chi us + chi v ∈ B ∧ y + chi us - chi v ∈ B ∧
                  ω x + ω y ≤ ω (x - chi us + chi v) + ω (y + chi us - chi v) := by
              intro n
              induction n using Nat.strong_induction_on with
              | _ n ih =>
              intro x hx y hy hn us hus
              by_contra hfail
              push Not at hfail
              have husi : y us < x us := by simp at hus; omega
              -- choose u0
              obtain ⟨u0, hu0pos, hu0good⟩ : ∃ u0, 0 < (x - y) u0 ∧ (u0 ≠ us ∨ 2 ≤ (x - y) us) := by
                by_cases h2 : 2 ≤ (x - y) us
                · exact ⟨us, hus, Or.inr h2⟩
                by_contra hno
                push Not at hno
                have hd : ∀ w, w ≠ us → x w - y w ≤ 0 := by
                  intro w hw
                  by_contra hpos
                  have := (hno w (by simp; omega)).1
                  exact hw (by
                    by_contra hne
                    have := hno w (by simp; omega)
                    exact hne this.1)
                have hdus : x us - y us = 1 := by simp at h2; omega
                have hsum0 : ∑ w, (x w - y w) = 0 := by
                  rw [Finset.sum_sub_distrib, hsum x hx y hy]; simp
                obtain ⟨v, hv⟩ : ∃ v, x v - y v < 0 := by
                  by_contra hnv
                  push Not at hnv
                  have : ∑ w, (x w - y w) = x us - y us := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ us)]
                    have : ∑ w ∈ Finset.univ.erase us, (x w - y w) = 0 := by
                      apply Finset.sum_eq_zero
                      intro w hw
                      have := hd w (Finset.ne_of_mem_erase hw)
                      have := hnv w
                      omega
                    rw [this]; simp
                  omega
                have hvus : v ≠ us := by rintro rfl; omega
                have hsplit : ∑ w, (x w - y w) = (x us - y us) + ((x v - y v) +
                    ∑ w ∈ (Finset.univ.erase us).erase v, (x w - y w)) := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ us),
                    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hvus, Finset.mem_univ v⟩)]
                have hrest_le : ∑ w ∈ (Finset.univ.erase us).erase v, (x w - y w) ≤ 0 := by
                  apply Finset.sum_nonpos
                  intro w hw
                  exact hd w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw))
                have hdv : x v - y v = -1 := by omega
                have hrest0 : ∑ w ∈ (Finset.univ.erase us).erase v, (x w - y w) = 0 := by omega
                have hz : ∀ w ∈ (Finset.univ.erase us).erase v, x w - y w = 0 :=
                  (Finset.sum_eq_zero_iff_of_nonpos (fun w hw =>
                    hd w (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)))).mp hrest0
                have hxy : x - chi us + chi v = y := by
                  funext w
                  simp only [Pi.add_apply, Pi.sub_apply, chiapp]
                  by_cases h1 : w = us
                  · subst h1; simp [hvus.symm]; omega
                  by_cases h2' : w = v
                  · subst h2'; simp [h1]; omega
                  have := hz w (by simp [h1, h2'])
                  simp [h1, h2']; omega
                have hyx : y + chi us - chi v = x := by rw [← hxy]; abel
                have := hfail v (by simp; omega) (by rw [hxy]; exact hy) (by rw [hyx]; exact hx)
                rw [hxy, hyx] at this
                linarith
              have hu0i : y u0 < x u0 := by simp at hu0pos; omega
              -- the set N
              set N := Finset.univ.filter (fun v => (x - y) v < 0 ∧ y + chi u0 - chi v ∈ B) with hNdef
              have hN : N.Nonempty := by
                obtain ⟨v, hv, hvB⟩ := hb1 x hx y hy u0 hu0pos
                exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hvB⟩⟩
              obtain ⟨p, hpdef⟩ : ∃ p : V → ℝ, ∀ v, p v =
                  if x - chi us + chi v ∈ B then ω x - ω (x - chi us + chi v)
                  else if y + chi us - chi v ∈ B then ω (y + chi us - chi v) - ω y + 1 else 0 :=
                ⟨_, fun v => rfl⟩
              obtain ⟨v0, hv0N, hv0max⟩ := Finset.exists_max_image N
                (fun v => ω (y + chi u0 - chi v) - p v) hN
              obtain ⟨-, hv0neg, hy'B⟩ := Finset.mem_filter.mp hv0N
              have hv0i : x v0 < y v0 := by simp at hv0neg; omega
              have hu0v0 : u0 ≠ v0 := by rintro rfl; omega
              have husv0 : us ≠ v0 := by rintro rfl; omega
              have hdist : ∑ i, (x i - (y + chi u0 - chi v0) i).natAbs < n := by
                rw [← hn]
                apply Finset.sum_lt_sum
                · intro i _
                  simp only [Pi.add_apply, Pi.sub_apply, chiapp]
                  split_ifs <;> subst_vars <;> omega
                · refine ⟨u0, Finset.mem_univ _, ?_⟩
                  simp only [Pi.add_apply, Pi.sub_apply, chiapp, if_neg hu0v0]
                  simp
                  omega
              have hus' : 0 < (x - (y + chi u0 - chi v0)) us := by
                simp only [Pi.add_apply, Pi.sub_apply, chiapp, if_neg husv0]
                split_ifs with h
                · subst h
                  rcases hu0good with h | h
                  · exact absurd rfl h
                  · simp at h; omega
                · omega
              obtain ⟨v, hv', hxv, hy'v, hiii⟩ := ih _ hdist x hx _ hy'B rfl us hus'
              have hvu0 : v ≠ u0 := by
                rintro rfl
                simp only [Pi.add_apply, Pi.sub_apply, chiapp, if_neg hu0v0] at hv'
                simp at hv'
                omega
              have hdv : (x - y) v < 0 := by
                simp only [Pi.add_apply, Pi.sub_apply, chiapp, if_neg hvu0] at hv'
                simp only [Pi.sub_apply]
                split_ifs at hv' <;> omega
              have hvi : x v < y v := by simp at hdv; omega
              have hvus : v ≠ us := by rintro rfl; omega
              have hv0us : v0 ≠ us := fun h => husv0 h.symm
              have hEB : y - chi v0 - chi v + chi u0 + chi us ∈ B := by
                have : y - chi v0 - chi v + chi u0 + chi us = y + chi u0 - chi v0 + chi us - chi v := by
                  abel
                rw [this]; exact hy'v
              have hEeq : y + chi u0 - chi v0 + chi us - chi v = y - chi v0 - chi v + chi u0 + chi us := by
                abel
              rw [hEeq] at hiii
              obtain ⟨w, hw, hw1, hw2, hwω⟩ := hloc y hy v0 v u0 us (fun h => hu0v0 h.symm) hv0us
                hvu0 hvus hEB
              rcases hw with rfl | rfl
              · have e1 : y - chi v0 + chi w = y + chi w - chi v0 := by abel
                have e2 : y - chi v0 - chi v + chi w + chi us + chi v0 - chi w = y + chi us - chi v := by
                  abel
                rw [e1, e2] at hwω
                rw [e2] at hw2
                have := hfail v hdv hxv hw2
                linarith
              · have e1 : y - chi v0 + chi w = y + chi w - chi v0 := by abel
                have e2 : y - chi v0 - chi v + chi u0 + chi w + chi v0 - chi w = y + chi u0 - chi v := by
                  abel
                rw [e1, e2] at hwω
                rw [e1] at hw1
                rw [e2] at hw2
                have hvN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv, hw2⟩
                have hmax := hv0max v hvN
                have hpv : p v = ω x - ω (x - chi w + chi v) := by rw [hpdef, if_pos hxv]
                by_cases hx0 : x - chi w + chi v0 ∈ B
                · have hpv0 : p v0 = ω x - ω (x - chi w + chi v0) := by rw [hpdef, if_pos hx0]
                  have := hfail v0 hv0neg hx0 hw1
                  linarith
                · have hpv0 : p v0 = ω (y + chi w - chi v0) - ω y + 1 := by
                    rw [hpdef, if_neg hx0, if_pos hw1]
                  linarith
            intro x hx y hy u hu
            exact key _ x hx y hy rfl u hu

          have : Nonempty (B : Set (V → ℤ)) := ⟨⟨hB.choose, hB.choose_spec⟩⟩
          have : Finite (B : Set (V → ℤ)) := Finset.finite_toSet B
          -- the conjugate is bounded above by each of its terms
          have hconj_le : ∀ p : V → ℝ, ∀ x ∈ B,
              concaveConj B ω p ≤ pairing p (toReal x) - ω x := by
            intro p x hx
            unfold concaveConj
            exact ciInf_le (Set.finite_range _).bddBelow (⟨x, hx⟩ : (B : Set (V → ℤ)))
          -- easy half of the closure equality
          have hclos_ge : ∀ x ∈ B, ω x ≤ concaveClosure B ω (toReal x) := by
            intro x hx
            unfold concaveClosure
            refine le_ciInf (fun p => ?_)
            have := hconj_le p x hx
            linarith
          -- positive homogeneity of the support function
          have hsupp_hom : SteinitzExchange.LocalSupermod.IsPosHomogeneous
              (SteinitzExchange.LocalSupermod.supportMin B) := by
            intro c hc p
            unfold SteinitzExchange.LocalSupermod.supportMin
            rw [Real.mul_iInf_of_nonneg hc.le]
            congr 1
            funext x
            unfold SteinitzExchange.LocalSupermod.pairing
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
          -- positive homogeneity of every localization
          have hloc_hom : ∀ p₀ : V → ℝ, SteinitzExchange.LocalSupermod.IsPosHomogeneous
              (SteinitzExchange.LocalSupermod.localization (concaveConj B ω) p₀) := by
            intro p₀ c hc p
            unfold SteinitzExchange.LocalSupermod.localization
            open Pointwise in
            have : (fun b => SteinitzExchange.LocalSupermod.pairing (c • p) b) ''
                SteinitzExchange.LocalSupermod.superdiff (concaveConj B ω) p₀ =
                c • ((fun b => SteinitzExchange.LocalSupermod.pairing p b) ''
                SteinitzExchange.LocalSupermod.superdiff (concaveConj B ω) p₀) := by
              rw [← Set.image_smul, Set.image_image]
              congr 1
              funext b
              unfold SteinitzExchange.LocalSupermod.pairing
              rw [smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
            rw [this, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]
          -- (B1) from (EXC)
          have hbase_of_exc : SatisfiesEXC B ω →
              SteinitzExchange.LocalSupermod.IsIntegralBaseSet B := by
            intro h
            refine ⟨hB, fun x hx y hy u hu => ?_⟩
            obtain ⟨v, hv, h1, -, -⟩ := h x hx y hy u hu
            exact ⟨v, hv, h1⟩
          -- Deep step 1 (Lemma 4.5): an M-concave function is concave-extensible.
          have hF1 : SatisfiesEXC B ω → ∀ x ∈ B, concaveClosure B ω (toReal x) ≤ ω x := by
            intro hexc x hx
            clear gface lp_face b1minus loc_comb loc_to_global
            -- Deep step: a potential certifying local optimality (no positive exchange cycle).
            have hpot : ∃ p : V → ℝ, ∀ u v : V, x + chi u - chi v ∈ B →
                ω (x + chi u - chi v) - ω x ≤ p u - p v := by
              have chiapp : ∀ a i : V, (chi a : V → ℤ) i = if i = a then 1 else 0 := by
                intro a i; simp [chi, Pi.single_apply]
              have hself : ∀ a : V, x + chi a - chi a = x := by intro a; abel
              have hshort : ∀ a b c : V, x + chi a - chi b ∈ B → x + chi b - chi c ∈ B →
                  x + chi a - chi c ∈ B ∧ (ω (x + chi a - chi b) - ω x) + (ω (x + chi b - chi c) - ω x)
                    ≤ ω (x + chi a - chi c) - ω x := by
                intro a b c hab hbc
                by_cases h1 : a = b
                · subst h1; rw [hself]; exact ⟨hbc, by simp⟩
                by_cases h2 : b = c
                · subst h2; rw [hself]; exact ⟨hab, by simp⟩
                obtain ⟨v, hv, -, hmem, hω⟩ := hexc _ hab _ hbc a (by
                  simp only [Pi.sub_apply, Pi.add_apply, chiapp]
                  split_ifs <;> simp_all <;> omega)
                have hvb : v = b := by
                  by_contra hvb
                  simp only [Pi.sub_apply, Pi.add_apply, chiapp] at hv
                  split_ifs at hv <;> simp_all <;> omega
                subst hvb
                have e1 : x + chi a - chi v - chi a + chi v = x := by abel
                have e2 : x + chi v - chi c + chi a - chi v = x + chi a - chi c := by abel
                rw [e1, e2] at hω
                rw [e2] at hmem
                exact ⟨hmem, by linarith⟩
              obtain ⟨p, hpdef⟩ : ∃ p : V → ℝ, p = fun u =>
                  (Finset.univ.filter (fun w => x + chi u - chi w ∈ B)).sup'
                    ⟨u, by simp [hself, hx]⟩ (fun w => ω (x + chi u - chi w) - ω x) := ⟨_, rfl⟩
              refine ⟨p, fun u v huv => ?_⟩
              obtain ⟨w, hw, hpw⟩ := Finset.exists_mem_eq_sup'
                (⟨v, by simp [hself, hx]⟩ : (Finset.univ.filter (fun w => x + chi v - chi w ∈ B)).Nonempty)
                (fun w => ω (x + chi v - chi w) - ω x)
              have hw' : x + chi v - chi w ∈ B := (Finset.mem_filter.mp hw).2
              obtain ⟨huw, hle⟩ := hshort u v w huv hw'
              have hpu : ω (x + chi u - chi w) - ω x ≤ p u := by
                have hmemw : w ∈ Finset.univ.filter (fun w' => x + chi u - chi w' ∈ B) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
                rw [hpdef]
                exact Finset.le_sup' (fun w' => ω (x + chi u - chi w') - ω x) hmemw
              have hpv : p v = ω (x + chi v - chi w) - ω x := by rw [hpdef]; exact hpw
              rw [hpv]; linarith
            obtain ⟨p, hp⟩ := hpot
            have hpchi : ∀ (y : V → ℤ) (u v : V),
                pairing p (toReal (y + chi u - chi v)) = pairing p (toReal y) + p u - p v := by
              intro y u v
              unfold pairing toReal
              simp only [Pi.add_apply, Pi.sub_apply, chi, Int.cast_add, Int.cast_sub, mul_add, mul_sub,
                Finset.sum_add_distrib, Finset.sum_sub_distrib]
              simp [Pi.single_apply]
            have hpchi' : ∀ (y : V → ℤ) (u v : V),
                pairing p (toReal (y - chi u + chi v)) = pairing p (toReal y) - p u + p v := by
              intro y u v
              unfold pairing toReal
              simp only [Pi.add_apply, Pi.sub_apply, chi, Int.cast_add, Int.cast_sub, mul_add, mul_sub,
                Finset.sum_add_distrib, Finset.sum_sub_distrib]
              simp [Pi.single_apply]
            have hglob : ∀ y ∈ B, ω y - pairing p (toReal y) ≤ ω x - pairing p (toReal x) := by
              have key : ∀ n : ℕ, ∀ y ∈ B, ∑ v, (x v - y v).natAbs = n →
                  ω y - pairing p (toReal y) ≤ ω x - pairing p (toReal x) := by
                intro n
                induction n using Nat.strong_induction_on with
                | _ n ih =>
                intro y hy hn
                by_contra hlt
                push Not at hlt
                have hne : y ≠ x := by rintro rfl; exact lt_irrefl _ hlt
                obtain ⟨w, hw⟩ : ∃ w, y w ≠ x w := by
                  by_contra hno; push Not at hno; exact hne (funext hno)
                rcases lt_or_gt_of_ne hw with hlt' | hgt'
                · -- (x - y) w > 0 : exchange from x
                  have hu' : 0 < (x - y) w := by simp; omega
                  obtain ⟨v, hv, hx', hy', hω⟩ := hexc x hx y hy w hu'
                  have hvw : v ≠ w := by rintro rfl; omega
                  have hnb := hp v w (by rw [show x + chi v - chi w = x - chi w + chi v by abel]; exact hx')
                  rw [show x + chi v - chi w = x - chi w + chi v by abel] at hnb
                  have hd : ∑ i, (x i - (y + chi w - chi v) i).natAbs < n := by
                    rw [← hn]
                    apply Finset.sum_lt_sum
                    · intro i _
                      simp only [Pi.add_apply, Pi.sub_apply, chi, Pi.single_apply]
                      simp at hv
                      split_ifs <;> subst_vars <;> omega
                    · refine ⟨w, Finset.mem_univ _, ?_⟩
                      simp only [Pi.add_apply, Pi.sub_apply, chi, Pi.single_apply, if_neg hvw.symm]
                      simp
                      omega
                  have := ih _ hd _ hy' rfl
                  rw [hpchi] at this
                  linarith
                · -- (y - x) w > 0 : exchange from y
                  have hu' : 0 < (y - x) w := by simp; omega
                  obtain ⟨v, hv, hy', hx', hω⟩ := hexc y hy x hx w hu'
                  have hvw : v ≠ w := by rintro rfl; omega
                  have hnb := hp w v hx'
                  have hd : ∑ i, (x i - (y - chi w + chi v) i).natAbs < n := by
                    rw [← hn]
                    apply Finset.sum_lt_sum
                    · intro i _
                      simp only [Pi.add_apply, Pi.sub_apply, chi, Pi.single_apply]
                      simp at hv
                      split_ifs <;> subst_vars <;> omega
                    · refine ⟨w, Finset.mem_univ _, ?_⟩
                      simp only [Pi.add_apply, Pi.sub_apply, chi, Pi.single_apply, if_neg hvw.symm]
                      simp
                      omega
                  have := ih _ hd _ hy' rfl
                  rw [hpchi'] at this
                  linarith
              intro y hy
              exact key _ y hy rfl
            have hcx : concaveConj B ω p = pairing p (toReal x) - ω x := by
              apply le_antisymm (hconj_le p x hx)
              unfold concaveConj
              refine le_ciInf (fun y => ?_)
              have := hglob y.1 y.2
              linarith
            unfold concaveClosure
            have hbdd : BddBelow (Set.range fun q : V → ℝ => pairing q (toReal x) - concaveConj B ω q) := by
              refine ⟨ω x, ?_⟩
              rintro _ ⟨q, rfl⟩
              have := hconj_le q x hx
              simp only
              linarith
            calc (⨅ q : V → ℝ, (pairing q (toReal x) - concaveConj B ω q))
                ≤ pairing p (toReal x) - concaveConj B ω p := ciInf_le hbdd p
              _ = ω x := by rw [hcx]; ring
          have hF2gen : ∀ (B : Finset (V → ℤ)) (ω : (V → ℤ) → ℝ), B.Nonempty → SatisfiesEXC B ω →
              SteinitzExchange.LocalSupermod.SatisfiesC1 (SteinitzExchange.LocalSupermod.supportMin B) ∧
              SteinitzExchange.LocalSupermod.SatisfiesC2 (SteinitzExchange.LocalSupermod.supportMin B) := by
            intro B ω hB hexc
            clear gface lp_face b1minus loc_comb loc_to_global
            have : Nonempty (B : Set (V → ℤ)) := ⟨⟨hB.choose, hB.choose_spec⟩⟩
            have hgreedy : ∀ w : V → ℝ, ∀ x ∈ B,
                (∀ y ∈ B, ∑ v, w v * (x v : ℝ) ≤ ∑ v, w v * (y v : ℝ)) →
                ∀ S : Finset V, (∀ u v, u ∈ S → w u ≤ w v → v ∈ S) → ∀ y ∈ B, ∑ v ∈ S, x v ≤
                  ∑ v ∈ S, y v := by
              intro w x hx hmin S hS
              have key : ∀ n : ℕ, ∀ y ∈ B, ∑ v, (x v - y v).natAbs = n →
                  ∑ v ∈ S, x v ≤ ∑ v ∈ S, y v := by
                intro n
                induction n using Nat.strong_induction_on with
                | _ n ih =>
                intro y hy hn
                by_contra hlt
                push Not at hlt
                obtain ⟨u, huL, hu⟩ : ∃ u ∈ S, y u < x u := by
                  by_contra hno
                  push Not at hno
                  exact absurd (Finset.sum_le_sum hno) (not_le.mpr hlt)
                have hu' : 0 < (x - y) u := by simp; omega
                obtain ⟨v, hv, hx', hy', -⟩ := hexc x hx y hy u hu'
                have hvu : v ≠ u := by rintro rfl; omega
                by_cases hw : w v < w u
                · have h1 := hmin _ hx'
                  have : ∑ i, w i * (((x - chi u + chi v) i : ℤ) : ℝ) =
                      ∑ i, w i * (x i : ℝ) - w u + w v := by
                    simp only [Pi.add_apply, Pi.sub_apply, chi, Int.cast_add, Int.cast_sub, mul_add, mul_sub,
                      Finset.sum_add_distrib, Finset.sum_sub_distrib]
                    simp [Pi.single_apply]
                  linarith
                · push Not at hw
                  have hvL : v ∈ S := hS u v huL hw
                  have hd : ∑ i, (x i - (y + chi u - chi v) i).natAbs < n := by
                    rw [← hn]
                    apply Finset.sum_lt_sum
                    · intro i _
                      simp only [Pi.add_apply, Pi.sub_apply, chi, Pi.single_apply]
                      simp at hv
                      split_ifs <;> subst_vars <;> omega
                    · refine ⟨u, Finset.mem_univ _, ?_⟩
                      simp only [Pi.add_apply, Pi.sub_apply, chi, Pi.single_apply, if_neg hvu.symm]
                      simp only [Pi.sub_apply] at hu'
                      simp
                      omega
                  have := ih _ hd _ hy' rfl
                  have hs : ∑ i ∈ S, (y + chi u - chi v) i = ∑ i ∈ S, y i := by
                    simp only [Pi.add_apply, Pi.sub_apply, chi, Finset.sum_add_distrib, Finset.sum_sub_distrib]
                    rw [Finset.sum_pi_single' , Finset.sum_pi_single']
                    simp [huL, hvL]
                  omega
              intro y hy
              exact key _ y hy rfl
            -- support function at a minimizer
            have hsm : ∀ q : V → ℝ, ∀ x ∈ B, (∀ y ∈ B, ∑ v, q v * (x v : ℝ) ≤ ∑ v, q v * (y v : ℝ)) →
                SteinitzExchange.LocalSupermod.supportMin B q = ∑ v, q v * (x v : ℝ) := by
              intro q x hx hmin
              unfold SteinitzExchange.LocalSupermod.supportMin SteinitzExchange.LocalSupermod.pairing
                SteinitzExchange.LocalSupermod.toReal
              apply le_antisymm
              · exact ciInf_le (Set.finite_range _).bddBelow (⟨x, hx⟩ : (B : Set (V → ℤ)))
              · exact le_ciInf (fun y => hmin y.1 y.2)
            have hsm_le : ∀ q : V → ℝ, ∀ y ∈ B,
                SteinitzExchange.LocalSupermod.supportMin B q ≤ ∑ v, q v * (y v : ℝ) := by
              intro q y hy
              unfold SteinitzExchange.LocalSupermod.supportMin SteinitzExchange.LocalSupermod.pairing
                SteinitzExchange.LocalSupermod.toReal
              exact ciInf_le (Set.finite_range _).bddBelow (⟨y, hy⟩ : (B : Set (V → ℤ)))
            have hchar : ∀ (X : Finset V) (y : V → ℤ), ∑ v, SteinitzExchange.LocalSupermod.charVec X v * (y v : ℝ)
                = ((∑ v ∈ X, y v : ℤ) : ℝ) := by
              intro X y
              simp [SteinitzExchange.LocalSupermod.charVec, ite_mul, Finset.sum_ite_mem]
            have habel : ∀ (p : V → ℝ) (σ : Fin (Fintype.card V) ≃ V) (b : V → ℝ),
                ∑ v, p v * b v = ∑ j : Fin (Fintype.card V),
                (p (σ j) - (if hj : (j : ℕ) + 1 < Fintype.card V then p (σ ⟨(j : ℕ) + 1, hj⟩) else 0)) *
                  ∑ v ∈ Finset.univ.filter (fun v => σ.symm v ≤ j), b v := by
              intro p σ b
              set f : ℕ → ℝ := fun k => if h : k < (Fintype.card V) then p (σ ⟨k, h⟩) else 0 with hf
              have hc : ∀ j : Fin (Fintype.card V), (p (σ j) - (if hj : (j : ℕ) + 1 < (Fintype.card V) then p (σ ⟨(j : ℕ) + 1, hj⟩) else 0))
                  = f j - f (j + 1) := by
                intro j
                simp only [hf, dif_pos j.2]
              have hinner : ∀ j : Fin (Fintype.card V), ∑ v ∈ Finset.univ.filter (fun v => σ.symm v ≤ j), b v =
                  ∑ i : Fin (Fintype.card V), if i ≤ j then b (σ i) else 0 := by
                intro j
                rw [Finset.sum_filter]
                rw [← Equiv.sum_comp σ]
                simp
              have htel : ∀ i : ℕ, ∀ m : ℕ, ∑ k ∈ Finset.range m, (if i ≤ k then f k - f (k + 1) else 0) =
                  if i < m then f i - f m else 0 := by
                intro i m
                induction m with
                | zero => simp
                | succ m ih =>
                  rw [Finset.sum_range_succ, ih]
                  rcases lt_trichotomy i m with h | h | h
                  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]; ring
                  · subst h; simp
                  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
              have hfn : f (Fintype.card V) = 0 := by simp [hf]
              simp_rw [hc, hinner, Finset.mul_sum]
              rw [Finset.sum_comm]
              rw [← Equiv.sum_comp σ]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              have : ∑ j : Fin (Fintype.card V), (f j - f (j + 1)) * (if i ≤ j then b (σ i) else 0) =
                  (∑ k ∈ Finset.range (Fintype.card V), (if (i : ℕ) ≤ k then f k - f (k + 1) else 0)) * b (σ i) := by
                rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun k => (if (i : ℕ) ≤ k then f k - f (k + 1) else 0) * b (σ i))]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                by_cases h : i ≤ j
                · rw [if_pos h, if_pos (by exact_mod_cast h)]
                · rw [if_neg h, if_neg (by exact_mod_cast h)]; simp
              rw [this, htel, if_pos i.2, hfn]
              simp [hf, dif_pos i.2]
            have hconst : ∀ z ∈ B, ∀ y ∈ B, ∑ v, z v ≤ ∑ v, y v := by
              intro z hz y hy
              have := hgreedy 0 z hz (fun y _ => by simp) Finset.univ (fun _ _ _ _ => Finset.mem_univ _) y hy
              simpa using this
            refine ⟨?_, ?_⟩
            · intro X Y
              set w : V → ℝ := fun v => SteinitzExchange.LocalSupermod.charVec X v +
                SteinitzExchange.LocalSupermod.charVec Y v with hw
              obtain ⟨x, hx, hxmin⟩ := B.exists_min_image (fun y => ∑ v, w v * (y v : ℝ)) hB
              have hI := hgreedy w x hx hxmin (X ∩ Y) (by
                intro u v hu huv
                simp only [hw, SteinitzExchange.LocalSupermod.charVec] at huv
                rw [Finset.mem_inter] at hu ⊢
                by_contra h
                rw [not_and_or] at h
                rcases h with h | h <;> simp [hu.1, hu.2, h] at huv <;> split_ifs at huv <;> linarith)
              have hU := hgreedy w x hx hxmin (X ∪ Y) (by
                intro u v hu huv
                simp only [hw, SteinitzExchange.LocalSupermod.charVec] at huv
                rw [Finset.mem_union] at hu ⊢
                by_contra h
                push Not at h
                rcases hu with hu | hu <;> simp [hu, h.1, h.2] at huv <;> split_ifs at huv <;> linarith)
              show SteinitzExchange.LocalSupermod.supportMin B (SteinitzExchange.LocalSupermod.charVec X) +
                  SteinitzExchange.LocalSupermod.supportMin B (SteinitzExchange.LocalSupermod.charVec Y) ≤
                  SteinitzExchange.LocalSupermod.supportMin B (SteinitzExchange.LocalSupermod.charVec (X ∪ Y)) +
                  SteinitzExchange.LocalSupermod.supportMin B (SteinitzExchange.LocalSupermod.charVec (X ∩ Y))
              rw [hsm (SteinitzExchange.LocalSupermod.charVec (X ∪ Y)) x hx
                  (fun y hy => by rw [hchar, hchar]; exact_mod_cast hU y hy),
                hsm (SteinitzExchange.LocalSupermod.charVec (X ∩ Y)) x hx
                  (fun y hy => by rw [hchar, hchar]; exact_mod_cast hI y hy)]
              have h1 := hsm_le (SteinitzExchange.LocalSupermod.charVec X) x hx
              have h2 := hsm_le (SteinitzExchange.LocalSupermod.charVec Y) x hx
              rw [hchar] at h1 h2 ⊢
              rw [hchar]
              have := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := x)
              have : ((∑ v ∈ X ∪ Y, x v : ℤ) : ℝ) + ((∑ v ∈ X ∩ Y, x v : ℤ) : ℝ) =
                  ((∑ v ∈ X, x v : ℤ) : ℝ) + ((∑ v ∈ Y, x v : ℤ) : ℝ) := by exact_mod_cast this
              linarith
            · intro p σ hanti
              set w : V → ℝ := fun v => -(((σ.symm v : ℕ)) : ℝ) with hw
              obtain ⟨x, hx, hxmin⟩ := B.exists_min_image (fun y => ∑ v, w v * (y v : ℝ)) hB
              have hVj : ∀ j : Fin (Fintype.card V), ∀ y ∈ B,
                  ∑ v ∈ Finset.univ.filter (fun v => σ.symm v ≤ j), x v ≤
                  ∑ v ∈ Finset.univ.filter (fun v => σ.symm v ≤ j), y v := by
                intro j
                refine hgreedy w x hx hxmin _ ?_
                intro u v hu huv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                simp only [hw, neg_le_neg_iff, Nat.cast_le] at huv
                exact le_trans (Fin.le_def.mpr huv) hu
              have hcoef : ∀ j : Fin (Fintype.card V), ∀ hj : (j : ℕ) + 1 < Fintype.card V,
                  0 ≤ p (σ j) - p (σ ⟨(j : ℕ) + 1, hj⟩) := by
                intro j hj
                have := hanti (show j ≤ ⟨(j : ℕ) + 1, hj⟩ from Fin.le_def.mpr (by simp))
                simp only [Function.comp] at this
                linarith
              have hlast : ∀ j : Fin (Fintype.card V), ¬ ((j : ℕ) + 1 < Fintype.card V) →
                  Finset.univ.filter (fun v => σ.symm v ≤ j) = Finset.univ := by
                intro j hj
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                rw [Fin.le_def]
                have := (σ.symm v).2
                omega
              have hxopt : ∀ y ∈ B, ∑ v, p v * (x v : ℝ) ≤ ∑ v, p v * (y v : ℝ) := by
                intro y hy
                rw [habel p σ (fun v => (x v : ℝ)), habel p σ (fun v => (y v : ℝ))]
                apply Finset.sum_le_sum
                intro j _
                by_cases hj : (j : ℕ) + 1 < Fintype.card V
                · rw [dif_pos hj]
                  apply mul_le_mul_of_nonneg_left _ (hcoef j hj)
                  have := hVj j y hy
                  exact_mod_cast this
                · rw [hlast j hj]
                  have h1 := hconst x hx y hy
                  have h2 := hconst y hy x hx
                  have : ∑ v, (x v : ℝ) = ∑ v, (y v : ℝ) := by exact_mod_cast le_antisymm h1 h2
                  rw [this]
              rw [hsm p x hx hxopt, habel p σ (fun v => (x v : ℝ))]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              congr 1
              rw [hsm _ x hx (fun y hy => by rw [hchar, hchar]; exact_mod_cast hVj j y hy), hchar]
              push_cast
              rfl
          have hF2 : SatisfiesEXC B ω → SteinitzExchange.LocalSupermod.SatisfiesC1
                (SteinitzExchange.LocalSupermod.supportMin B) ∧
              SteinitzExchange.LocalSupermod.SatisfiesC2
                (SteinitzExchange.LocalSupermod.supportMin B) := fun hexc => hF2gen B ω hB hexc
          -- Deep step 3 (Theorem 5.3, forward): every localization of ω° is matroidal.
          have hF3 : SatisfiesEXC B ω → ∀ p₀ : V → ℝ, SteinitzExchange.LocalSupermod.SatisfiesC1
                (SteinitzExchange.LocalSupermod.localization (concaveConj B ω) p₀) ∧
              SteinitzExchange.LocalSupermod.SatisfiesC2
                (SteinitzExchange.LocalSupermod.localization (concaveConj B ω) p₀) := by
            intro hexc p₀
            clear gface lp_face b1minus loc_comb loc_to_global
            set f : (V → ℤ) → ℝ := fun x => pairing p₀ (toReal x) - ω x with hf
            obtain ⟨x₀, hx₀, hx₀min⟩ := B.exists_min_image f hB
            have hc : concaveConj B ω p₀ = f x₀ := by
              apply le_antisymm (hconj_le p₀ x₀ hx₀)
              unfold concaveConj
              exact le_ciInf (fun y => hx₀min y.1 y.2)
            set A := B.filter (fun x => f x = f x₀) with hA
            have hAne : A.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
            have hpairlin : ∀ (q : V → ℝ) (x y x' y' : V → ℤ), x' + y' = x + y →
                pairing q (toReal x') + pairing q (toReal y') = pairing q (toReal x) + pairing q (toReal y) := by
              intro q x y x' y' h
              unfold pairing toReal
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              have := congrFun h v
              simp only [Pi.add_apply] at this
              have : ((x' v : ℤ) : ℝ) + (y' v : ℝ) = (x v : ℝ) + (y v : ℝ) := by exact_mod_cast this
              rw [← mul_add, ← mul_add, this]
            have hexcA : SatisfiesEXC A (fun _ => (0 : ℝ)) := by
              intro x hx y hy u hu
              rw [Finset.mem_filter] at hx hy
              obtain ⟨v, hv, hx', hy', hω⟩ := hexc x hx.1 y hy.1 u hu
              refine ⟨v, hv, ?_, ?_, le_refl _⟩
              · have h1 := hx₀min _ hx'
                have h2 := hx₀min _ hy'
                have hl := hpairlin p₀ x y (x - chi u + chi v) (y + chi u - chi v) (by abel)
                have e1 := hx.2
                have e2 := hy.2
                simp only [hf] at h1 h2 e1 e2 ⊢
                refine Finset.mem_filter.mpr ⟨hx', ?_⟩
                linarith
              · have h1 := hx₀min _ hx'
                have h2 := hx₀min _ hy'
                have hl := hpairlin p₀ x y (x - chi u + chi v) (y + chi u - chi v) (by abel)
                have e1 := hx.2
                have e2 := hy.2
                simp only [hf] at h1 h2 e1 e2 ⊢
                refine Finset.mem_filter.mpr ⟨hy', ?_⟩
                linarith
            have hloc : SteinitzExchange.LocalSupermod.localization (concaveConj B ω) p₀ =
                SteinitzExchange.LocalSupermod.supportMin A := by
              funext p
              have hAsub : ∀ x ∈ A, x ∈ B ∧ f x = f x₀ := fun x hx => Finset.mem_filter.mp hx
              obtain ⟨xs, hxs, hxsmin⟩ := A.exists_min_image
                (fun y => SteinitzExchange.LocalSupermod.pairing p (SteinitzExchange.LocalSupermod.toReal y)) hAne
              have : Nonempty (A : Set (V → ℤ)) := ⟨⟨xs, hxs⟩⟩
              have hsmA : SteinitzExchange.LocalSupermod.supportMin A p =
                  SteinitzExchange.LocalSupermod.pairing p (SteinitzExchange.LocalSupermod.toReal xs) := by
                unfold SteinitzExchange.LocalSupermod.supportMin
                apply le_antisymm
                · exact ciInf_le (Set.finite_range _).bddBelow (⟨xs, hxs⟩ : (A : Set (V → ℤ)))
                · exact le_ciInf (fun y => hxsmin y.1 y.2)
              rw [hsmA]
              set m := SteinitzExchange.LocalSupermod.pairing p (SteinitzExchange.LocalSupermod.toReal xs)
                with hm
              -- pairing identities
              have hPeq : ∀ (q b : V → ℝ), SteinitzExchange.LocalSupermod.pairing q b = pairing q b := by
                intro q b; rfl
              have hTeq : ∀ x : V → ℤ, SteinitzExchange.LocalSupermod.toReal x = toReal x := by
                intro x; rfl
              have hsub : ∀ (q r b : V → ℝ), pairing (q - r) b = pairing q b - pairing r b := by
                intro q r b
                unfold pairing
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun v _ => ?_)
                simp [sub_mul]
              have hadd : ∀ (q r b : V → ℝ) (ε : ℝ), pairing (q + ε • r) b = pairing q b + ε * pairing r b := by
                intro q r b ε
                unfold pairing
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun v _ => ?_)
                simp [add_mul, mul_assoc]
              have hmemA : ∀ x ∈ A, toReal x ∈ SteinitzExchange.LocalSupermod.superdiff (concaveConj B ω) p₀ := by
                intro x hx
                obtain ⟨hxB, hfx⟩ := hAsub x hx
                intro q
                have h1 := hconj_le q x hxB
                rw [hc, hPeq, hsub]
                simp only [hf] at hfx
                linarith
              apply IsLeast.csInf_eq
              refine ⟨⟨toReal xs, hmemA xs hxs, by rw [hm, hTeq]⟩, ?_⟩
              rintro _ ⟨b, hb, rfl⟩
              show m ≤ SteinitzExchange.LocalSupermod.pairing p b
              -- choose ε
              set g : (V → ℤ) → ℝ := fun x => if f x = f x₀ then 1 else
                (f x - f x₀) / (|m - pairing p (toReal x)| + 1) with hg
              have hgpos : ∀ x ∈ B, 0 < g x := by
                intro x hx
                simp only [hg]
                split_ifs with h
                · exact one_pos
                · apply div_pos
                  · have := hx₀min x hx
                    exact lt_of_le_of_ne (by linarith) (fun h' => h (by linarith))
                  · positivity
              set ε := B.inf' hB g with hε
              have hεpos : 0 < ε := (Finset.lt_inf'_iff hB).mpr (fun x hx => hgpos x hx)
              have hεle : ∀ x ∈ B, ε ≤ g x := fun x hx => Finset.inf'_le _ hx
              have hFlow : f x₀ + ε * m ≤ concaveConj B ω (p₀ + ε • p) := by
                unfold concaveConj
                refine le_ciInf (fun y => ?_)
                obtain ⟨y, hy⟩ := y
                simp only
                rw [hadd]
                have hfy := hx₀min y hy
                by_cases hyA : f y = f x₀
                · have : y ∈ A := Finset.mem_filter.mpr ⟨hy, hyA⟩
                  have h2 := hxsmin y this
                  rw [hPeq, hTeq] at h2
                  simp only [hf] at hyA
                  nlinarith
                · have h3 := hεle y hy
                  simp only [hg, if_neg hyA] at h3
                  have hD : 0 < |m - pairing p (toReal y)| + 1 := by positivity
                  rw [le_div_iff₀ hD] at h3
                  have h4 : ε * (m - pairing p (toReal y)) ≤ ε * (|m - pairing p (toReal y)| + 1) := by
                    apply mul_le_mul_of_nonneg_left _ hεpos.le
                    have := le_abs_self (m - pairing p (toReal y))
                    linarith
                  simp only [hf] at h3 ⊢
                  nlinarith
              have hbq := hb (p₀ + ε • p)
              rw [hc, hPeq, show p₀ + ε • p - p₀ = ε • p by abel] at hbq
              have : pairing (ε • p) b = ε * pairing p b := by
                have := hadd 0 p b ε
                simpa [pairing] using this
              rw [this] at hbq
              rw [hPeq]
              have : ε * m ≤ ε * pairing p b := by linarith
              exact le_of_mul_le_mul_left this hεpos
            rw [hloc]
            exact hF2gen A _ hAne hexcA
          -- Deep step 4 (Theorem 4.4 + (5.12)): concave-extensible with M-convex faces gives (EXC).
          have hR : (∀ x ∈ B, ω x = concaveClosure B ω (toReal x)) →
              SteinitzExchange.LocalSupermod.IsMatroidal (SteinitzExchange.LocalSupermod.supportMin B) →
              (∀ p₀ : V → ℝ, SteinitzExchange.LocalSupermod.IsMatroidal
                (SteinitzExchange.LocalSupermod.localization (concaveConj B ω) p₀)) →
              SatisfiesEXC B ω := by
            intro h1 h2 h3
            -- support-function facts
            have hsmle : ∀ (A : Finset (V → ℤ)) (X : Finset V) (b : V → ℤ), b ∈ A →
                SteinitzExchange.LocalSupermod.supportMin A (SteinitzExchange.LocalSupermod.charVec X)
                  ≤ ((∑ v ∈ X, b v : ℤ) : ℝ) := by
              intro A X b hb
              unfold SteinitzExchange.LocalSupermod.supportMin
              refine (ciInf_le (Set.finite_range _).bddBelow (⟨b, hb⟩ : (A : Set (V → ℤ)))).trans
                (le_of_eq ?_)
              simp [SteinitzExchange.LocalSupermod.pairing, SteinitzExchange.LocalSupermod.toReal,
                SteinitzExchange.LocalSupermod.charVec, ite_mul, Finset.sum_ite_mem]
            have hsmconst : ∀ (A : Finset (V → ℤ)) (s : ℤ), A.Nonempty → (∀ a ∈ A, ∑ v, a v = s) →
                SteinitzExchange.LocalSupermod.supportMin A
                  (SteinitzExchange.LocalSupermod.charVec Finset.univ) = (s : ℝ) := by
              intro A s hA hs
              obtain ⟨a, ha⟩ := hA
              have : Nonempty (A : Set (V → ℤ)) := ⟨⟨a, ha⟩⟩
              apply le_antisymm
              · have := hsmle A Finset.univ a ha
                rw [hs a ha] at this
                exact this
              · unfold SteinitzExchange.LocalSupermod.supportMin
                refine le_ciInf (fun b => le_of_eq ?_)
                have hb := hs b.1 b.2
                have : SteinitzExchange.LocalSupermod.pairing
                    (SteinitzExchange.LocalSupermod.charVec Finset.univ)
                    (SteinitzExchange.LocalSupermod.toReal b.1) = ((∑ v, b.1 v : ℤ) : ℝ) := by
                  simp [SteinitzExchange.LocalSupermod.pairing, SteinitzExchange.LocalSupermod.toReal,
                    SteinitzExchange.LocalSupermod.charVec]
                rw [this, hb]
            -- constant sum on B
            have hsumB : ∀ a ∈ B, ∀ b ∈ B, ∑ v, a v = ∑ v, b v := by
              have hn : 0 < Fintype.card V := Fintype.card_pos
              set σ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm with hσ
              have key := h2.2.2 (fun _ => -1) σ (by intro i j _; simp)
              set j₀ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩ with hj₀
              rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _) (fun j _ hne => by
                have : (j : ℕ) + 1 < Fintype.card V := by
                  have h1 := j.2
                  have h2 : (j : ℕ) ≠ Fintype.card V - 1 := fun h => hne (Fin.ext h)
                  omega
                simp [dif_pos this])] at key
              have hnot : ¬ ((j₀ : ℕ) + 1 < Fintype.card V) := by simp [hj₀]; omega
              have hfull : Finset.univ.filter (fun v => σ.symm v ≤ j₀) = Finset.univ := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                rw [Fin.le_def]
                have := (σ.symm v).2
                simp [hj₀]
                omega
              rw [dif_neg hnot, hfull] at key
              have hneg : ∀ a ∈ B, SteinitzExchange.LocalSupermod.supportMin B (fun _ => -1) ≤
                  -((∑ v, a v : ℤ) : ℝ) := by
                intro a ha
                unfold SteinitzExchange.LocalSupermod.supportMin
                refine (ciInf_le (Set.finite_range _).bddBelow (⟨a, ha⟩ : (B : Set (V → ℤ)))).trans
                  (le_of_eq ?_)
                simp [SteinitzExchange.LocalSupermod.pairing, SteinitzExchange.LocalSupermod.toReal]
              intro a ha b hb
              have e1 := hneg a ha
              have e2 := hsmle B Finset.univ b hb
              rw [key] at e1
              have e3 : ((∑ v, a v : ℤ) : ℝ) ≤ ((∑ v, b v : ℤ) : ℝ) := by
                have : ((∑ v ∈ Finset.univ, b v : ℤ) : ℝ) = ((∑ v, b v : ℤ) : ℝ) := rfl
                linarith
              have e4 := hneg b hb
              have e5 := hsmle B Finset.univ a ha
              rw [key] at e4
              have e6 : ((∑ v, b v : ℤ) : ℝ) ≤ ((∑ v, a v : ℤ) : ℝ) := by
                have : ((∑ v ∈ Finset.univ, a v : ℤ) : ℝ) = ((∑ v, a v : ℤ) : ℝ) := rfl
                linarith
              exact_mod_cast le_antisymm e3 e6
            -- faces
            have hlocgen : ∀ p₀ : V → ℝ, SteinitzExchange.LocalSupermod.localization (concaveConj B ω) p₀ =
                SteinitzExchange.LocalSupermod.supportMin
                  (B.filter (fun x => pairing p₀ (toReal x) - ω x = concaveConj B ω p₀)) ∧
                (B.filter (fun x => pairing p₀ (toReal x) - ω x = concaveConj B ω p₀)).Nonempty := by
              intro p₀
              set f : (V → ℤ) → ℝ := fun x => pairing p₀ (toReal x) - ω x with hf
              obtain ⟨x₀, hx₀, hx₀min⟩ := B.exists_min_image f hB
              have hc : concaveConj B ω p₀ = f x₀ := by
                apply le_antisymm (hconj_le p₀ x₀ hx₀)
                unfold concaveConj
                exact le_ciInf (fun y => hx₀min y.1 y.2)
              set A := B.filter (fun x => f x = f x₀) with hA
              have hAne : A.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
              have hloc : SteinitzExchange.LocalSupermod.localization (concaveConj B ω) p₀ =
                  SteinitzExchange.LocalSupermod.supportMin A := by
                funext p
                have hAsub : ∀ x ∈ A, x ∈ B ∧ f x = f x₀ := fun x hx => Finset.mem_filter.mp hx
                obtain ⟨xs, hxs, hxsmin⟩ := A.exists_min_image
                  (fun y => SteinitzExchange.LocalSupermod.pairing p (SteinitzExchange.LocalSupermod.toReal y)) hAne
                have : Nonempty (A : Set (V → ℤ)) := ⟨⟨xs, hxs⟩⟩
                have hsmA : SteinitzExchange.LocalSupermod.supportMin A p =
                    SteinitzExchange.LocalSupermod.pairing p (SteinitzExchange.LocalSupermod.toReal xs) := by
                  unfold SteinitzExchange.LocalSupermod.supportMin
                  apply le_antisymm
                  · exact ciInf_le (Set.finite_range _).bddBelow (⟨xs, hxs⟩ : (A : Set (V → ℤ)))
                  · exact le_ciInf (fun y => hxsmin y.1 y.2)
                rw [hsmA]
                set m := SteinitzExchange.LocalSupermod.pairing p (SteinitzExchange.LocalSupermod.toReal xs)
                  with hm
                -- pairing identities
                have hPeq : ∀ (q b : V → ℝ), SteinitzExchange.LocalSupermod.pairing q b = pairing q b := by
                  intro q b; rfl
                have hTeq : ∀ x : V → ℤ, SteinitzExchange.LocalSupermod.toReal x = toReal x := by
                  intro x; rfl
                have hsub : ∀ (q r b : V → ℝ), pairing (q - r) b = pairing q b - pairing r b := by
                  intro q r b
                  unfold pairing
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl (fun v _ => ?_)
                  simp [sub_mul]
                have hadd : ∀ (q r b : V → ℝ) (ε : ℝ), pairing (q + ε • r) b = pairing q b + ε * pairing r b := by
                  intro q r b ε
                  unfold pairing
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun v _ => ?_)
                  simp [add_mul, mul_assoc]
                have hmemA : ∀ x ∈ A, toReal x ∈ SteinitzExchange.LocalSupermod.superdiff (concaveConj B ω) p₀ := by
                  intro x hx
                  obtain ⟨hxB, hfx⟩ := hAsub x hx
                  intro q
                  have h1 := hconj_le q x hxB
                  rw [hc, hPeq, hsub]
                  simp only [hf] at hfx
                  linarith
                apply IsLeast.csInf_eq
                refine ⟨⟨toReal xs, hmemA xs hxs, by rw [hm, hTeq]⟩, ?_⟩
                rintro _ ⟨b, hb, rfl⟩
                show m ≤ SteinitzExchange.LocalSupermod.pairing p b
                -- choose ε
                set g : (V → ℤ) → ℝ := fun x => if f x = f x₀ then 1 else
                  (f x - f x₀) / (|m - pairing p (toReal x)| + 1) with hg
                have hgpos : ∀ x ∈ B, 0 < g x := by
                  intro x hx
                  simp only [hg]
                  split_ifs with h
                  · exact one_pos
                  · apply div_pos
                    · have := hx₀min x hx
                      exact lt_of_le_of_ne (by linarith) (fun h' => h (by linarith))
                    · positivity
                set ε := B.inf' hB g with hε
                have hεpos : 0 < ε := (Finset.lt_inf'_iff hB).mpr (fun x hx => hgpos x hx)
                have hεle : ∀ x ∈ B, ε ≤ g x := fun x hx => Finset.inf'_le _ hx
                have hFlow : f x₀ + ε * m ≤ concaveConj B ω (p₀ + ε • p) := by
                  unfold concaveConj
                  refine le_ciInf (fun y => ?_)
                  obtain ⟨y, hy⟩ := y
                  simp only
                  rw [hadd]
                  have hfy := hx₀min y hy
                  by_cases hyA : f y = f x₀
                  · have : y ∈ A := Finset.mem_filter.mpr ⟨hy, hyA⟩
                    have h2 := hxsmin y this
                    rw [hPeq, hTeq] at h2
                    simp only [hf] at hyA
                    nlinarith
                  · have h3 := hεle y hy
                    simp only [hg, if_neg hyA] at h3
                    have hD : 0 < |m - pairing p (toReal y)| + 1 := by positivity
                    rw [le_div_iff₀ hD] at h3
                    have h4 : ε * (m - pairing p (toReal y)) ≤ ε * (|m - pairing p (toReal y)| + 1) := by
                      apply mul_le_mul_of_nonneg_left _ hεpos.le
                      have := le_abs_self (m - pairing p (toReal y))
                      linarith
                    simp only [hf] at h3 ⊢
                    nlinarith
                have hbq := hb (p₀ + ε • p)
                rw [hc, hPeq, show p₀ + ε • p - p₀ = ε • p by abel] at hbq
                have : pairing (ε • p) b = ε * pairing p b := by
                  have := hadd 0 p b ε
                  simpa [pairing] using this
                rw [this] at hbq
                rw [hPeq]
                have : ε * m ≤ ε * pairing p b := by linarith
                exact le_of_mul_le_mul_left this hεpos
              have hAeq : B.filter (fun x => pairing p₀ (toReal x) - ω x = concaveConj B ω p₀) = A := by
                rw [hA, hc]
              rw [hAeq]
              exact ⟨hloc, hAne⟩
            have hAfmat : ∀ p₀ : V → ℝ, SteinitzExchange.LocalSupermod.IsMatroidal
                (SteinitzExchange.LocalSupermod.supportMin
                  (B.filter (fun x => pairing p₀ (toReal x) - ω x = concaveConj B ω p₀))) := by
              intro p₀
              rw [← (hlocgen p₀).1]
              exact h3 p₀
            -- integer points of the hull of a face lie in the face
            have hconvAf : ∀ (p₀ : V → ℝ) (z : V → ℤ), z ∈ B →
                toReal z ∈ convexHull ℝ (toReal '' ((B.filter (fun x =>
                  pairing p₀ (toReal x) - ω x = concaveConj B ω p₀) : Finset (V → ℤ)) : Set (V → ℤ))) →
                z ∈ B.filter (fun x => pairing p₀ (toReal x) - ω x = concaveConj B ω p₀) := by
              intro p₀ z hz hzh
              refine Finset.mem_filter.mpr ⟨hz, le_antisymm ?_ (hconj_le p₀ z hz)⟩
              have hzc := h1 z hz
              have hsub : ∀ q : V → ℝ, pairing p₀ (toReal z) - concaveConj B ω p₀ ≤
                  pairing q (toReal z) - concaveConj B ω q := by
                intro q
                have hS : convexHull ℝ (toReal '' ((B.filter (fun x =>
                    pairing p₀ (toReal x) - ω x = concaveConj B ω p₀) : Finset (V → ℤ)) : Set (V → ℤ))) ⊆
                    {b : V → ℝ | concaveConj B ω q ≤ pairing q b - pairing p₀ b + concaveConj B ω p₀} := by
                  apply convexHull_min
                  · rintro _ ⟨a, ha, rfl⟩
                    have ha' := Finset.mem_filter.mp ha
                    have := hconj_le q a ha'.1
                    simp only [Set.mem_setOf_eq]
                    linarith [ha'.2]
                  · intro b1 hb1 b2 hb2 t1 t2 ht1 ht2 ht
                    simp only [Set.mem_setOf_eq] at hb1 hb2 ⊢
                    have hlin : ∀ r : V → ℝ, pairing r (t1 • b1 + t2 • b2) =
                        t1 * pairing r b1 + t2 * pairing r b2 := by
                      intro r
                      unfold pairing
                      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl (fun v _ => ?_)
                      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                      ring
                    rw [hlin, hlin]
                    have e1 := mul_le_mul_of_nonneg_left hb1 ht1
                    have e2 := mul_le_mul_of_nonneg_left hb2 ht2
                    have e3 : concaveConj B ω q = t1 * concaveConj B ω q + t2 * concaveConj B ω q := by
                      rw [← add_mul, ht, one_mul]
                    have e4 : concaveConj B ω p₀ = t1 * concaveConj B ω p₀ + t2 * concaveConj B ω p₀ := by
                      rw [← add_mul, ht, one_mul]
                    linarith only [e1, e2, e3, e4]
                have := hS hzh
                simp only [Set.mem_setOf_eq] at this
                linarith
              have : pairing p₀ (toReal z) - concaveConj B ω p₀ ≤ concaveClosure B ω (toReal z) := by
                unfold concaveClosure
                exact le_ciInf hsub
              linarith
            have hmemAf : ∀ (p₀ : V → ℝ) (z : V → ℤ), (∀ X : Finset V,
                SteinitzExchange.LocalSupermod.supportMin
                  (B.filter (fun x => pairing p₀ (toReal x) - ω x = concaveConj B ω p₀))
                  (SteinitzExchange.LocalSupermod.charVec X) ≤ ((∑ v ∈ X, z v : ℤ) : ℝ)) →
                ((∑ v, z v : ℤ) : ℝ) ≤ SteinitzExchange.LocalSupermod.supportMin
                  (B.filter (fun x => pairing p₀ (toReal x) - ω x = concaveConj B ω p₀))
                  (SteinitzExchange.LocalSupermod.charVec Finset.univ) →
                z ∈ B.filter (fun x => pairing p₀ (toReal x) - ω x = concaveConj B ω p₀) := by
              intro p₀ z hz hzV
              have hh := gface _ (hlocgen p₀).2 (hAfmat p₀).2.2 z hz hzV
              have hzB : z ∈ B := by
                rw [hhole z]
                unfold hull
                refine convexHull_mono (Set.image_mono ?_) hh
                intro a ha
                exact (Finset.mem_filter.mp ha).1
              exact hconvAf p₀ z hzB hh
            have hmemB : ∀ z : V → ℤ, (∀ X : Finset V, SteinitzExchange.LocalSupermod.supportMin B
                (SteinitzExchange.LocalSupermod.charVec X) ≤ ((∑ v ∈ X, z v : ℤ) : ℝ)) →
                ((∑ v, z v : ℤ) : ℝ) ≤ SteinitzExchange.LocalSupermod.supportMin B
                  (SteinitzExchange.LocalSupermod.charVec Finset.univ) → z ∈ B := by
              intro z hz hzV
              rw [hhole z]
              exact gface B hB h2.2.2 z hz hzV
            have hb1 : ∀ x ∈ B, ∀ y ∈ B, ∀ u : V, 0 < (x - y) u →
                ∃ v : V, (x - y) v < 0 ∧ y + chi u - chi v ∈ B :=
              fun x hx y hy u hu => b1minus B hB h2.2.1 hsumB hmemB x y hx hy u hu
            have hpairlin : ∀ (q : V → ℝ) (x y x' y' : V → ℤ), x' + y' = x + y →
                pairing q (toReal x') + pairing q (toReal y') = pairing q (toReal x) + pairing q (toReal y) := by
              intro q x y x' y' h
              unfold pairing toReal
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              have := congrFun h v
              simp only [Pi.add_apply] at this
              have : ((x' v : ℤ) : ℝ) + (y' v : ℝ) = (x v : ℝ) + (y v : ℝ) := by exact_mod_cast this
              rw [← mul_add, ← mul_add, this]
            have hlocal : ∀ x ∈ B, ∀ u0 u1 v0 v1 : V, u0 ≠ v0 → u0 ≠ v1 → u1 ≠ v0 → u1 ≠ v1 →
                x - chi u0 - chi u1 + chi v0 + chi v1 ∈ B →
                ∃ v : V, (v = v0 ∨ v = v1) ∧ x - chi u0 + chi v ∈ B ∧
                  (x - chi u0 - chi u1 + chi v0 + chi v1) + chi u0 - chi v ∈ B ∧
                  ω x + ω (x - chi u0 - chi u1 + chi v0 + chi v1) ≤
                    ω (x - chi u0 + chi v) + ω ((x - chi u0 - chi u1 + chi v0 + chi v1) + chi u0 - chi v) := by
              intro x hx u0 u1 v0 v1 h00 h01 h10 h11 hy
              have hc : (1/2 : ℝ) • toReal x + (1/2 : ℝ) • toReal (x - chi u0 - chi u1 + chi v0 + chi v1) ∈
                  convexHull ℝ (toReal '' (B : Set (V → ℤ))) :=
                (convex_convexHull ℝ _)
                  (subset_convexHull ℝ _ (Set.mem_image_of_mem toReal (Finset.mem_coe.mpr hx)))
                  (subset_convexHull ℝ _ (Set.mem_image_of_mem toReal (Finset.mem_coe.mpr hy)))
                  (by norm_num) (by norm_num) (by norm_num)
              obtain ⟨p₀, K, hK, μ, hμ0, hμ1, hμc, hμeq⟩ := lp_face B ω _ hc
              obtain ⟨b₀, hb₀, hμb₀⟩ : ∃ b ∈ B, 0 < μ b := by
                by_contra hno
                push Not at hno
                have : ∑ b ∈ B, μ b ≤ 0 := Finset.sum_nonpos (fun b hb => hno b hb)
                linarith
              have hFK : concaveConj B ω p₀ = -K := by
                apply le_antisymm
                · have := hconj_le p₀ b₀ hb₀
                  have := hμeq b₀ hb₀ hμb₀
                  linarith
                · unfold concaveConj
                  refine le_ciInf (fun b => ?_)
                  have := hK b.1 b.2
                  linarith
              set Af := B.filter (fun x => pairing p₀ (toReal x) - ω x = concaveConj B ω p₀) with hAfdef
              have hsupp : ∀ b ∈ B, 0 < μ b → b ∈ Af := by
                intro b hb hμb
                refine Finset.mem_filter.mpr ⟨hb, ?_⟩
                have := hμeq b hb hμb
                rw [hFK]; linarith
              have hgc : ∀ X : Finset V, SteinitzExchange.LocalSupermod.supportMin Af
                  (SteinitzExchange.LocalSupermod.charVec X) ≤
                  (((∑ v ∈ X, x v : ℤ) : ℝ) + ((∑ v ∈ X, (x - chi u0 - chi u1 + chi v0 + chi v1) v : ℤ) : ℝ)) / 2 := by
                intro X
                have hcoord : ∀ v, ∑ b ∈ B, μ b * (b v : ℝ) =
                    (1/2 : ℝ) * (x v : ℝ) + (1/2 : ℝ) * ((x - chi u0 - chi u1 + chi v0 + chi v1) v : ℝ) := by
                  intro v
                  have := congrFun hμc v
                  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toReal] at this
                  exact this
                have hsumX : ∑ b ∈ B, μ b * ((∑ v ∈ X, b v : ℤ) : ℝ) =
                    (((∑ v ∈ X, x v : ℤ) : ℝ) + ((∑ v ∈ X, (x - chi u0 - chi u1 + chi v0 + chi v1) v : ℤ) : ℝ)) / 2 := by
                  push_cast
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  rw [← Finset.sum_add_distrib, Finset.sum_div]
                  refine Finset.sum_congr rfl (fun v _ => ?_)
                  rw [hcoord v]
                  push_cast
                  ring
                rw [← hsumX]
                have hle : ∀ b ∈ B, μ b * SteinitzExchange.LocalSupermod.supportMin Af
                    (SteinitzExchange.LocalSupermod.charVec X) ≤ μ b * ((∑ v ∈ X, b v : ℤ) : ℝ) := by
                  intro b hb
                  rcases (hμ0 b hb).lt_or_eq with h | h
                  · exact mul_le_mul_of_nonneg_left (hsmle Af X b (hsupp b hb h)) h.le
                  · rw [← h]; simp
                calc SteinitzExchange.LocalSupermod.supportMin Af (SteinitzExchange.LocalSupermod.charVec X)
                    = ∑ b ∈ B, μ b * SteinitzExchange.LocalSupermod.supportMin Af
                        (SteinitzExchange.LocalSupermod.charVec X) := by rw [← Finset.sum_mul, hμ1, one_mul]
                  _ ≤ _ := Finset.sum_le_sum hle
              have hsumV : SteinitzExchange.LocalSupermod.supportMin Af
                  (SteinitzExchange.LocalSupermod.charVec Finset.univ) = ((∑ v, x v : ℤ) : ℝ) :=
                hsmconst Af _ (hlocgen p₀).2 (fun a ha => hsumB a (Finset.mem_filter.mp ha).1 x hx)
              obtain ⟨v, hv, hz, hz'⟩ := loc_comb Af (hlocgen p₀).2 (hAfmat p₀).2.1 (hmemAf p₀) x u0 u1 v0 v1
                h00 h01 h10 h11 hsumV hgc
              have hz1 := Finset.mem_filter.mp hz
              have hz2 := Finset.mem_filter.mp hz'
              refine ⟨v, hv, hz1.1, hz2.1, ?_⟩
              have e1 := hconj_le p₀ x hx
              have e2 := hconj_le p₀ _ hy
              have hl := hpairlin p₀ x (x - chi u0 - chi u1 + chi v0 + chi v1) (x - chi u0 + chi v)
                ((x - chi u0 - chi u1 + chi v0 + chi v1) + chi u0 - chi v) (by abel)
              linarith [hz1.2, hz2.2]
            exact loc_to_global B ω hsumB hb1 hlocal
          constructor
          · intro hexc
            refine ⟨fun x hx => le_antisymm (hclos_ge x hx) (hF1 hexc x hx),
              ⟨hsupp_hom, (hF2 hexc).1, (hF2 hexc).2⟩,
              fun p₀ => ⟨hloc_hom p₀, (hF3 hexc p₀).1, (hF3 hexc p₀).2⟩⟩
          · rintro ⟨h1, h2, h3⟩
            exact hR h1 h2 h3)
