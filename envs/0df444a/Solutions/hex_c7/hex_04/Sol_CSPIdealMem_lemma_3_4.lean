-- Prove2me | solution 1 for CSPIdealMem.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:48:49.967194+00:00
-- url     : https://prove2.me/submissions/f6020006-b215-42df-ac6a-3d8d431c5173

import Mathlib
import Definitions.hex_1e.hex_1e.Def_CSPIdealMem_Indicator

open CSPIdealMem

namespace P2M_c704b4bf

lemma rot_pow_eq_one (m : ℕ) : (finRotate (m+2))^(m+2) = 1 := by
  have h1 := Equiv.Perm.IsCycle.orderOf (isCycle_finRotate (n := m))
  rw [support_finRotate, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : (finRotate (m+2))^(orderOf (finRotate (m+2))) = 1 := pow_orderOf_eq_one _
  rwa [h1] at h2

lemma iter_rot {m : ℕ} {β : Type*} (σ : Equiv.Perm (Fin m)) (a : Fin m → β) (k : ℕ) :
    (fun a : Fin m → β => a ∘ σ)^[k] a = a ∘ ⇑(σ ^ k) := by
  induction k generalizing a with
  | zero => funext i; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ', Equiv.Perm.coe_mul]
    rfl

lemma rot_fix_iff {m : ℕ} {β : Type*} (a : Fin (m+2) → β) :
    a ∘ finRotate (m+2) = a ↔ a = fun _ => a 0 := by
  constructor
  · intro h
    have h1 : ∀ i : Fin (m+2), a (i + 1) = a i := by
      intro i; have := congrFun h i; simpa [finRotate_apply] using this
    funext i
    obtain ⟨k, hk⟩ := i
    induction k with
    | zero => rfl
    | succ k ih =>
      have := h1 ⟨k, by omega⟩
      rw [← ih (by omega), ← this]
      congr 1
      ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
  · intro h
    funext i
    simp only [Function.comp_apply]
    rw [h]

lemma rot_sum {p : ℕ} [hp : Fact p.Prime] {β : Type*} [Fintype β] [DecidableEq β]
    (w : (Fin p → β) → ZMod p) (hw : ∀ a, w (a ∘ finRotate p) = w a) :
    ∑ a, w a = ∑ c : β, w (fun _ => c) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [← Finset.sum_fiberwise Finset.univ w (fun a => w a)]
  rw [← Finset.sum_fiberwise Finset.univ (fun c : β => w (fun _ => c)) (fun c => w (fun _ => c))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_congr rfl (fun a ha => (Finset.mem_filter.mp ha).2)]
  rw [Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [ZMod.natCast_eq_natCast_iff]
  let T := {a : Fin (m+2) → β // w a = r}
  let f : Function.End T := fun a => ⟨a.1 ∘ finRotate (m+2), by rw [hw]; exact a.2⟩
  have hf : f ^ (m+2) ^ 1 = 1 := by
    rw [pow_one]
    show (f^[m+2] : T → T) = id
    funext a
    apply Subtype.ext
    have key : ∀ k : ℕ, (f^[k] a).1 =
        (fun a : Fin (m+2) → β => a ∘ finRotate (m+2))^[k] a.1 := by
      intro k
      induction k generalizing a with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rw [key, iter_rot, rot_pow_eq_one]
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := m+2) (n := 1) hf
  have hT : Fintype.card T = (Finset.univ.filter (fun a => w a = r)).card :=
    Fintype.card_subtype _
  have hF : Fintype.card f.fixedPoints =
      (Finset.univ.filter (fun c : β => w (fun _ => c) = r)).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    exact {
      toFun := fun x => ⟨x.1.1 0, by
        have hx : f x.1 = x.1 := x.2
        have h2 : x.1.1 ∘ finRotate (m+2) = x.1.1 := congrArg Subtype.val hx
        rw [rot_fix_iff] at h2
        rw [← h2]; exact x.1.2⟩
      invFun := fun c => ⟨⟨fun _ => c.1, c.2⟩, by
        show f _ = _
        apply Subtype.ext
        rfl⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        have hx : f x.1 = x.1 := x.2
        have h2 : x.1.1 ∘ finRotate (m+2) = x.1.1 := congrArg Subtype.val hx
        rw [rot_fix_iff] at h2
        exact h2.symm
      right_inv := by
        intro c
        rfl }
  rw [← hT, ← hF]
  exact hmod


lemma common_den {β : Type*} [Fintype β] (x : β → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ u : β → ℤ, ∀ b, (N : ℚ) * x b = u b := by
  classical
  refine ⟨∏ b, (x b).den, Finset.prod_pos (fun b _ => (x b).pos),
    fun b => (((∏ c, (x c).den) / (x b).den : ℕ) : ℤ) * (x b).num, ?_⟩
  intro b
  have hd : (x b).den ∣ ∏ c, (x c).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
  obtain ⟨e, he⟩ := hd
  dsimp only
  rw [he, Nat.mul_div_cancel_left _ (x b).pos]
  push_cast
  rw [mul_comm ((x b).den : ℚ) e, mul_assoc, Rat.den_mul_eq_num]

lemma frob {β : Type*} [Fintype β] [DecidableEq β] {p : ℕ} (hp : p.Prime)
    (D : (β → ℚ) → (β → ℚ))
    (hD : ∀ u : β → ℤ, ∃ v : β → ℤ, D (fun b => (u b : ℚ)) = (fun b => (v b : ℚ)) ∧
      ∀ b, (p : ℤ) ∣ u b - v b)
    (K : Submodule ℚ (β → ℚ)) (δ : β → ℚ)
    (hK : ∀ y ∈ K ⊔ Submodule.span ℚ {δ}, D y ∈ K) : δ ∈ K := by
  by_contra hδ
  obtain ⟨f, hfδ, hfK⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hδ inferInstance
  have hfK' : ∀ κ ∈ K, f κ = 0 := by
    intro κ hκ
    have : f κ ∈ K.map f := Submodule.mem_map_of_mem hκ
    rw [hfK] at this
    simpa using this
  set Y := K ⊔ Submodule.span ℚ {δ} with hY
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have step : ∀ u : β → ℤ, (fun b => (u b : ℚ)) ∈ Y →
      ∃ u' : β → ℤ, (fun b => (u' b : ℚ)) ∈ Y ∧
        f (fun b => (u b : ℚ)) = (p : ℚ) * f (fun b => (u' b : ℚ)) := by
    intro u hu
    obtain ⟨v, hv, hdiv⟩ := hD u
    have hvK : (fun b => (v b : ℚ)) ∈ K := hv ▸ hK _ hu
    choose w hw using hdiv
    have hsplit : (fun b => (u b : ℚ)) =
        (fun b => (v b : ℚ)) + (p : ℚ) • (fun b => (w b : ℚ)) := by
      funext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (u b : ℚ) - v b = p * w b := by exact_mod_cast hw b
      linarith
    refine ⟨w, ?_, ?_⟩
    · have : (fun b => (w b : ℚ)) =
          (p : ℚ)⁻¹ • ((fun b => (u b : ℚ)) - (fun b => (v b : ℚ))) := by
        rw [hsplit]
        funext b
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact Y.smul_mem _ (Y.sub_mem hu (Submodule.mem_sup_left hvK))
    · rw [hsplit, map_add, map_smul, hfK' _ hvK, zero_add, smul_eq_mul]
  have iter : ∀ m : ℕ, ∀ u : β → ℤ, (fun b => (u b : ℚ)) ∈ Y →
      ∃ u' : β → ℤ, (fun b => (u' b : ℚ)) ∈ Y ∧
        f (fun b => (u b : ℚ)) = (p : ℚ) ^ m * f (fun b => (u' b : ℚ)) := by
    intro m
    induction m with
    | zero => intro u hu; exact ⟨u, hu, by simp⟩
    | succ m ih =>
      intro u hu
      obtain ⟨u1, hu1, h1⟩ := step u hu
      obtain ⟨u2, hu2, h2⟩ := ih u1 hu1
      exact ⟨u2, hu2, by rw [h1, h2]; ring⟩
  obtain ⟨N, hN, c, hc⟩ := common_den (fun b => f (fun j => if b = j then 1 else 0))
  have hfint : ∀ u : β → ℤ,
      (N : ℚ) * f (fun b => (u b : ℚ)) = ((∑ b, u b * c b : ℤ) : ℚ) := by
    intro u
    rw [LinearMap.pi_apply_eq_sum_univ f, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [smul_eq_mul, ← hc b]; ring
  have hzero : ∀ u : β → ℤ, (fun b => (u b : ℚ)) ∈ Y → f (fun b => (u b : ℚ)) = 0 := by
    intro u hu
    have hdvd : ∀ m : ℕ, (p : ℤ) ^ m ∣ ∑ b, u b * c b := by
      intro m
      obtain ⟨u', hu', heq⟩ := iter m u hu
      refine ⟨∑ b, u' b * c b, ?_⟩
      have h1 := hfint u
      have h2 := hfint u'
      have : ((∑ b, u b * c b : ℤ) : ℚ) = (((p : ℤ) ^ m * ∑ b, u' b * c b : ℤ) : ℚ) := by
        rw [← h1, heq, Int.cast_mul, ← h2]
        push_cast
        ring
      exact_mod_cast this
    have hz : ∑ b, u b * c b = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (hdvd (∑ b, u b * c b).natAbs)
      have := Nat.lt_pow_self (n := (∑ b, u b * c b).natAbs) hp.one_lt
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
    have h1 := hfint u
    rw [hz] at h1
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    simpa [hN'] using h1
  obtain ⟨M, hM, uδ, huδ⟩ := common_den δ
  have hscale : (fun b => (uδ b : ℚ)) = (M : ℚ) • δ := by
    funext b; simp [← huδ b]
  have hmem : (fun b => (uδ b : ℚ)) ∈ Y := by
    rw [hscale]
    exact Y.smul_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self δ))
  have := hzero uδ hmem
  rw [hscale, map_smul, smul_eq_mul] at this
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  exact hfδ (by simpa [hM'] using this)

section blocks

variable {α : Type} [Fintype α] {n d k : ℕ}

lemma Tt_zero_of (t : (Fin k → α) → α) (h : Fin k → Bd α n d) (S : Sd n d) (j : Fin k)
    (hj : h j S = 0) : Tt t h S = 0 := by
  funext b
  simp only [Tt, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro a _
  split_ifs with hc
  · apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [hj]; rfl
  · rfl

lemma Tt_congr_block (t : (Fin k → α) → α) (h h' : Fin k → Bd α n d) (S : Sd n d)
    (hh : ∀ j, h j S = h' j S) : Tt t h S = Tt t h' S := by
  funext b
  simp only [Tt, hh]

end blocks

lemma Tt_int {α : Type} [Fintype α] [DecidableEq α] {n d p : ℕ} [Fact p.Prime]
    (t : (Fin p → α) → α) (hti : IsIdempotent t) (htc : IsCyclic t) (S : Sd n d)
    (u : (↥S.1 → α) → ℤ) :
    ∃ v : (↥S.1 → α) → ℤ,
      Tt t (fun _ => (Pi.single S (fun a => (u a : ℚ)) : Bd α n d)) S = (fun b => (v b : ℚ)) ∧
      ∀ b, (p : ℤ) ∣ u b - v b := by
  refine ⟨fun b => ∑ a : Fin p → (↥S.1 → α),
    if (fun x => t (fun j => a j x)) = b then ∏ j, u (a j) else 0, ?_, ?_⟩
  · funext b
    simp only [Tt, Pi.single_eq_same]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hc : (fun x => t (fun j => a j x)) = b
    · simp [hc]
    · simp [hc]
  · intro b
    dsimp only
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    rw [rot_sum (fun a : Fin p → (↥S.1 → α) =>
      if (fun x => t (fun j => a j x)) = b then ∏ j, ((u (a j) : ℤ) : ZMod p) else 0) ?hw]
    · have hconst : ∀ c : ↥S.1 → α, (fun x => t (fun _ => c x)) = c := by
        intro c; funext x; exact hti (c x)
      simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_ite_eq' Finset.univ b]
      simp [ZMod.pow_card]
    · intro a
      have hrot : (fun x => t (fun j => (a ∘ finRotate p) j x)) =
          (fun x => t (fun j => a j x)) := by
        funext x
        exact (htc.2 (fun j => a j x)).symm
      simp only [hrot]
      congr 1
      exact Equiv.prod_comp (finRotate p) (fun j => ((u (a j) : ℤ) : ZMod p))

end P2M_c704b4bf

open P2M_c704b4bf in
theorem solution {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {n d p : ℕ} (hp : p.Prime) (t : (Fin p → α) → α)
    (hti : IsIdempotent t) (htc : IsCyclic t) (H : Submodule ℚ (Bd α n d))
    (hH : ClosedUnder t H) (z : Bd α n d) :
    z ∈ H ↔ (∀ S : Sd n d, ∃ h ∈ H, h S = z S) ∧
      (∀ S T : Sd n d, S ≠ T → ∃ h ∈ H, h S = z S ∧ h T = z T) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := htc.1
  constructor
  · intro hz
    exact ⟨fun S => ⟨z, hz, rfl⟩, fun S T _ => ⟨z, hz, rfl, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    have main : ∀ U : Finset (Sd n d), ∃ h ∈ H, ∀ S ∈ U, h S = z S := by
      intro U
      induction U using Finset.strongInduction with
      | H U ih =>
        by_cases h3 : ∃ S₀ ∈ U, ∃ S₁ ∈ U, ∃ S₂ ∈ U, S₀ ≠ S₁ ∧ S₀ ≠ S₂ ∧ S₁ ≠ S₂
        · obtain ⟨S₀, hS₀, S₁, hS₁, S₂, hS₂, h01, h02, h12⟩ := h3
          obtain ⟨g0, hg0H, hg0⟩ := ih (U.erase S₀) (Finset.erase_ssubset hS₀)
          obtain ⟨g1, hg1H, hg1⟩ := ih (U.erase S₁) (Finset.erase_ssubset hS₁)
          obtain ⟨g2, hg2H, hg2⟩ := ih (U.erase S₂) (Finset.erase_ssubset hS₂)
          let K : Submodule ℚ ((↥S₀.1 → α) → ℚ) :=
            { carrier := {x | ∃ w ∈ H, w S₀ = x ∧ ∀ S ∈ U, S ≠ S₀ → w S = 0}
              add_mem' := by
                rintro x y ⟨w1, hw1, rfl, hz1⟩ ⟨w2, hw2, rfl, hz2⟩
                exact ⟨w1 + w2, H.add_mem hw1 hw2, rfl, fun S hS hne => by
                  simp [hz1 S hS hne, hz2 S hS hne]⟩
              zero_mem' := ⟨0, H.zero_mem, rfl, fun _ _ _ => rfl⟩
              smul_mem' := by
                rintro c x ⟨w, hw, rfl, hz⟩
                exact ⟨c • w, H.smul_mem c hw, rfl, fun S hS hne => by simp [hz S hS hne]⟩ }
          have hKmem : ∀ x, x ∈ K ↔ ∃ w ∈ H, w S₀ = x ∧ ∀ S ∈ U, S ≠ S₀ → w S = 0 :=
            fun x => Iff.rfl
          have hδK : z S₀ - g0 S₀ ∈ K := by
            apply frob hp (fun y => Tt t (fun _ => (Pi.single S₀ y : Bd α n d)) S₀)
            · intro u
              exact Tt_int t hti htc S₀ u
            · intro y hy
              obtain ⟨κ, hκ, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy2
              obtain ⟨wκ, hwκH, hwκ0, hwκz⟩ := (hKmem κ).mp hκ
              have e10 : g1 S₀ = z S₀ := hg1 S₀ (Finset.mem_erase.mpr ⟨h01, hS₀⟩)
              have e20 : g2 S₀ = z S₀ := hg2 S₀ (Finset.mem_erase.mpr ⟨h02, hS₀⟩)
              have hv0 : (wκ - c • (g0 - g1)) S₀ = κ + c • (z S₀ - g0 S₀) := by
                simp only [Pi.sub_apply, Pi.smul_apply, e10, hwκ0]
                rw [smul_sub, smul_sub]; abel
              have hv'0 : (wκ - c • (g0 - g2)) S₀ = κ + c • (z S₀ - g0 S₀) := by
                simp only [Pi.sub_apply, Pi.smul_apply, e20, hwκ0]
                rw [smul_sub, smul_sub]; abel
              have hvS : ∀ S ∈ U, S ≠ S₀ → S ≠ S₁ → (wκ - c • (g0 - g1)) S = 0 := by
                intro S hS hS0 hS1
                simp only [Pi.sub_apply, Pi.smul_apply, hwκz S hS hS0,
                  hg0 S (Finset.mem_erase.mpr ⟨hS0, hS⟩), hg1 S (Finset.mem_erase.mpr ⟨hS1, hS⟩),
                  sub_self, smul_zero]
              have hv'S₁ : (wκ - c • (g0 - g2)) S₁ = 0 := by
                simp only [Pi.sub_apply, Pi.smul_apply, hwκz S₁ hS₁ (Ne.symm h01),
                  hg0 S₁ (Finset.mem_erase.mpr ⟨Ne.symm h01, hS₁⟩),
                  hg2 S₁ (Finset.mem_erase.mpr ⟨h12, hS₁⟩), sub_self, smul_zero]
              let hv : Fin p → Bd α n d := fun j =>
                if (j : ℕ) = 0 then wκ - c • (g0 - g1) else wκ - c • (g0 - g2)
              have hvH : ∀ j, hv j ∈ H := by
                intro j
                simp only [hv]
                split_ifs
                · exact H.sub_mem hwκH (H.smul_mem c (H.sub_mem hg0H hg1H))
                · exact H.sub_mem hwκH (H.smul_mem c (H.sub_mem hg0H hg2H))
              refine (hKmem _).mpr ⟨Tt t hv, hH hv hvH, ?_, ?_⟩
              · apply Tt_congr_block
                intro j
                rw [Pi.single_eq_same]
                simp only [hv]
                split_ifs
                · exact hv0
                · exact hv'0
              · intro S hS hne
                by_cases hS1 : S = S₁
                · subst hS1
                  apply Tt_zero_of t hv S ⟨1, by omega⟩
                  simp only [hv, one_ne_zero, if_false]
                  exact hv'S₁
                · apply Tt_zero_of t hv S ⟨0, by omega⟩
                  simp only [hv, if_true]
                  exact hvS S hS hne hS1
          obtain ⟨w, hwH, hw0, hwz⟩ := (hKmem _).mp hδK
          refine ⟨g0 + w, H.add_mem hg0H hwH, fun S hS => ?_⟩
          by_cases hS0 : S = S₀
          · subst hS0
            simp only [Pi.add_apply, hw0]
            abel
          · simp only [Pi.add_apply, hwz S hS hS0, hg0 S (Finset.mem_erase.mpr ⟨hS0, hS⟩),
              add_zero]
        · push Not at h3
          rcases U.eq_empty_or_nonempty with hU | ⟨S, hS⟩
          · exact ⟨0, H.zero_mem, by simp [hU]⟩
          · by_cases hall : ∀ T ∈ U, T = S
            · obtain ⟨g, hgH, hg⟩ := h1 S
              exact ⟨g, hgH, fun T hT => by rw [hall T hT]; exact hg⟩
            · push Not at hall
              obtain ⟨T, hT, hTS⟩ := hall
              obtain ⟨g, hgH, hgS, hgT⟩ := h2 S T (Ne.symm hTS)
              refine ⟨g, hgH, fun R hR => ?_⟩
              by_cases hRS : R = S
              · rw [hRS]; exact hgS
              · have := h3 S hS T hT R hR (Ne.symm hTS) (Ne.symm hRS)
                rw [← this]; exact hgT
    obtain ⟨h, hH', hall⟩ := main Finset.univ
    have : h = z := funext fun S => hall S (Finset.mem_univ S)
    rw [← this]; exact hH'
