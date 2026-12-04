-- Prove2me | solution 1 for GlobalTheory.CobRel.coeff_subst_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:39:08.595488+00:00
-- url     : https://prove2.me/submissions/d0d90123-b186-4006-94d5-4ebea6aefb65

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ba.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesSubstCoeffSubMemIdealStatement
import Definitions.hex_75.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFormalGroupLawEvalPointsOfDegreeLeOneStatement
import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowFirstAddSecondThreeGroupsStatement
import Definitions.hex_21.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowSecondAddThirdThreeGroupsStatement
import Definitions.hex_62.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZeroStatement
import Definitions.hex_4b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZeroStatement
import Definitions.hex_f9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryDegreePartCocycleModIdeal
import Theorems.hex_08.hex_30.Thm_GlobalTheory_SubstMod_order_prod_sub_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobRel

theorem solution : ∀ {B Q σ τ : Type} [CommRing B] [CommRing Q] [Algebra B Q] [Fintype σ] (N : Ideal B) (u ℓ : σ → MvPowerSeries τ B), (∀ s, constantCoeff (u s) = 0) → (∀ s (β : τ →₀ ℕ), β.degree ≤ 1 → coeff β (u s) = coeff β (ℓ s)) → ∀ (m : ℕ) (c : MvPowerSeries σ Q), (∀ α : σ →₀ ℕ, α.degree < m → ∃ b ∈ N, coeff α c = algebraMap B Q b) → ∀ (w : τ →₀ ℕ), w.degree = m → ∃ r ∈ N, coeff w (subst (up Q u) c) - coeff w (subst (up Q ℓ) c) = algebraMap B Q r := by
  have order_pow_sub_pow {R τ : Type} [CommRing R] (u l : MvPowerSeries τ R)
      (hu : constantCoeff u = 0) (hl : constantCoeff l = 0) (hul : (2 : ℕ∞) ≤ (u - l).order)
      (n : ℕ) : (n : ℕ∞) + 1 ≤ (u ^ n - l ^ n).order := by
    have := GlobalTheory.SubstMod.order_prod_sub_prod (Finset.range n) (fun _ => u) (fun _ => l) (fun _ => 1)
      (fun _ _ => by simpa using one_le_order_iff_constCoeff_eq_zero.mpr hu)
      (fun _ _ => by simpa using one_le_order_iff_constCoeff_eq_zero.mpr hl)
      (fun _ _ => by simpa [one_add_one_eq_two] using hul)
    simpa [Finset.prod_const] using this
  have order_monoProd_sub {R σ τ : Type} [CommRing R] (u l : σ → MvPowerSeries τ R)
      (hu : ∀ s, constantCoeff (u s) = 0) (hl : ∀ s, constantCoeff (l s) = 0)
      (hul : ∀ s, (2 : ℕ∞) ≤ (u s - l s).order) (α : σ →₀ ℕ) :
      (α.degree : ℕ∞) + 1 ≤
        ((α.prod fun s e => u s ^ e) - α.prod fun s e => l s ^ e).order := by
    have := GlobalTheory.SubstMod.order_prod_sub_prod α.support (fun s => u s ^ α s) (fun s => l s ^ α s) α
      (fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hu s))
      (fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hl s))
      (fun s _ => order_pow_sub_pow _ _ (hu s) (hl s) (hul s) _)
    rw [Finsupp.degree_apply]
    push_cast
    exact this
  intro B Q σ τ _ _ _ _ N u ℓ hu hl m c hc w hw
  have hℓ : ∀ s, constantCoeff (ℓ s) = 0 := fun s => by
    rw [← coeff_zero_eq_constantCoeff_apply, ← hl s 0 (by simp), coeff_zero_eq_constantCoeff_apply,
      hu s]
  have hul : ∀ s, (2 : ℕ∞) ≤ (u s - ℓ s).order := fun s =>
    nat_le_order (n := 2) fun β hβ => by
      rw [map_sub, hl s β (by omega), sub_self]
  have hU : HasSubst (up Q u) := hasSubst_of_constantCoeff_zero fun s => by
    simp [up, hu s]
  have hL : HasSubst (up Q ℓ) := hasSubst_of_constantCoeff_zero fun s => by
    simp [up, hℓ s]
  rw [coeff_subst hU, coeff_subst hL,
    ← finsum_sub_distrib (coeff_subst_finite hU c w) (coeff_subst_finite hL c w)]
  refine finsum_induction (fun x : Q => ∃ r ∈ N, x = algebraMap B Q r) ⟨0, N.zero_mem, by simp⟩
    (fun x y ⟨r, hr, hx⟩ ⟨t, ht, hy⟩ => ⟨r + t, N.add_mem hr ht, by rw [hx, hy, map_add]⟩)
    fun α => ?_
  have hprod : ∀ v : σ → MvPowerSeries τ B, (α.prod fun s e => up Q v s ^ e) =
      map (algebraMap B Q) (α.prod fun s e => v s ^ e) := by
    intro v
    simp only [up, Finsupp.prod, map_prod, map_pow]
  rw [hprod u, hprod ℓ, coeff_map, coeff_map, smul_eq_mul, smul_eq_mul, ← mul_sub, ← map_sub,
    ← map_sub]
  by_cases h : α.degree < m
  · obtain ⟨b, hb, hcb⟩ := hc α h
    exact ⟨b * _, N.mul_mem_right _ hb, by rw [hcb, map_mul]⟩
  · have h0 : coeff w ((α.prod fun s e => u s ^ e) - α.prod fun s e => ℓ s ^ e) = 0 := by
      refine coeff_of_lt_order (lt_of_lt_of_le ?_ (order_monoProd_sub u ℓ hu hℓ hul α))
      have : w.degree ≤ α.degree := by omega
      exact_mod_cast Nat.lt_succ_of_le this
    exact ⟨0, N.zero_mem, by rw [h0, map_zero, mul_zero]⟩
