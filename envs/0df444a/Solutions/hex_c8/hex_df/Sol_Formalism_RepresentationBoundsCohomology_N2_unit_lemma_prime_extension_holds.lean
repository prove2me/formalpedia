-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.unit_lemma_prime_extension_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:34.040494+00:00
-- url     : https://prove2.me/submissions/1ae8fcf4-190f-4ffe-8fde-bd8397a4af5c

import Definitions.hex_c3.hex_1d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatWPrimeExt
import Definitions.hex_90.hex_b7.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_Letters
import Definitions.hex_0e.hex_9e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueSeriesExpansionHolds
import Definitions.hex_6b.hex_2d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaPrimeExtensionHolds
import Theorems.hex_6d.hex_ca.Thm_Formalism_RepresentationBoundsCohomology_N2_cost_bound
import Theorems.hex_70.hex_72.Thm_Formalism_RepresentationBoundsCohomology_N2_cost_bound_kills_obstruction
import Theorems.hex_c5.hex_0c.Thm_Formalism_RepresentationBoundsCohomology_N2_residue_always_holds
import Theorems.hex_e6.hex_3e.Thm_Formalism_RepresentationBoundsCohomology_N2_residue_quotient_holds
import Theorems.hex_03.hex_88.Thm_Formalism_RepresentationBoundsCohomology_N2_residue_series_expansion_holds
import Theorems.hex_d6.hex_c2.Thm_Formalism_RepresentationBoundsCohomology_N2_unconditional_first_statement
import Theorems.hex_74.hex_8c.Thm_Formalism_RepresentationBoundsCohomology_N2_unit_lemma_prime_case_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatWPrimeExt := by
  intro ℓ _ hℓ A _ _ G n _ D _ _ _ _ Λ s H π₀ v hG hπ hL3 hs
  have hprime : ℓ.Prime := Fact.out
  have h3 : 3 ≤ ℓ := by have := hprime.two_le; omega
  have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  have hsH : ∀ i, s i ≤ H := fun i => (hs i).2 H (hL3 i)
  have hK : ∀ i, (Λ.pair i).Kills (π₀ ^ ((s i + (ℓ - 2)) / (ℓ - 1))) := by
    intro i x hx
    have hle : s i ≤ (ℓ - 1) * ((s i + (ℓ - 2)) / (ℓ - 1)) := by
      have h1 := Nat.div_add_mod (s i + (ℓ - 2)) (ℓ - 1)
      have h2 := Nat.mod_lt (s i + (ℓ - 2)) (show 0 < ℓ - 1 by omega)
      generalize (ℓ - 1) * ((s i + (ℓ - 2)) / (ℓ - 1)) = P at *
      generalize (s i + (ℓ - 2)) % (ℓ - 1) = R at *
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have e : (π₀ ^ ((s i + (ℓ - 2)) / (ℓ - 1))) • x =
        (v ^ ((s i + (ℓ - 2)) / (ℓ - 1)) * G.X ^ d) • (G.X ^ s i • x) := by
      rw [smul_smul, hπ, mul_pow, ← pow_mul, hd, pow_add]; ring_nf
    rw [e]
    exact (Λ.pair i).N'.smul_mem _ ((hs i).1 x hx)
  have hC : ∀ i, (Λ.pair i).Kills ((ℓ : A) ^ cost ℓ 0 (s i)) := by
    intro i
    have := cost_bound_kills_obstruction ℓ hℓ A G D (Λ.pair i) (s i) 0 hG (Nat.zero_le _) (hs i).1
    simpa using this
  have hcost : ∀ i, (cost ℓ 0 (s i) : ℝ) < (s i : ℝ) * ℓ / ((ℓ : ℝ) - 1) ^ 2 + cW ℓ H := by
    intro i
    have hb := cost_bound ℓ hℓ 0 (s i) H (Nat.zero_le _) (hsH i)
    have hcw : 1 + Real.logb ℓ ((H : ℝ) + 1) ≤ cW ℓ H := Nat.le_ceil _
    rw [Nat.cast_zero, sub_zero] at hb
    linarith
  have hQ : ∀ (i : ZMod n) (r : ℕ), (Λ.pair i).Kills ((ℓ : A) ^ r) →
      (Λ.pair i).Kills ((π₀ + (ℓ : A)) ^ ((s i + (ℓ - 2)) / (ℓ - 1) + r)) :=
    fun i r hr => residue_quotient_holds A D (Λ.pair i).N (Λ.pair i).N' π₀ ℓ _ _ (hK i) hr
  refine ⟨fun i a j haj => unconditional_first_statement ℓ hℓ A G D (Λ.pair i) (s i) H a j hG (hsH i) (hs i).1 haj,
    hK, hQ, fun i => hQ i _ (hC i), fun i => ?_, ?_⟩
  · have hA := residue_always_holds ℓ (s i) H (cW ℓ H) (cost ℓ 0 (s i)) h3 (hsH i) (hcost i).le
    refine ⟨hA.1, fun r hr => ?_⟩
    have hr' : (r : ℝ) ≤ (cost ℓ 0 (s i) : ℝ) := by exact_mod_cast hr
    linarith [hA.2]
  · intro Mi hi hP5 hE10 hdec hind
    obtain ⟨-, hfin, -, hcut⟩ :=
      unit_lemma_prime_case_holds ℓ hℓ A G n D Λ Mi hi s H hG hP5 hE10 hdec hind hL3 hs
    have hL : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have hL2 : (0 : ℝ) < (ℓ : ℝ) - 2 := by linarith
    have hrec : ∀ k, (s (k - 1) : ℝ) ≤
        ((Mi k + hi k : ℕ) : ℝ) + (cW ℓ H : ℝ) + 3 + (s k : ℝ) / ((ℓ : ℝ) - 1) := by
      intro k
      have h := hfin (k - 1) 1
      simpa using h
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · have hρ0 : (0 : ℝ) ≤ ((ℓ : ℝ) - 1)⁻¹ := (inv_pos.mpr hL).le
      have hρ1 : ((ℓ : ℝ) - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      set M : ℝ := ∑ k, ((Mi k + hi k : ℕ) : ℝ) with hM
      have hHM : ∀ k, ((Mi k + hi k : ℕ) : ℝ) ≤ M := fun k =>
        Finset.single_le_sum (f := fun k => ((Mi k + hi k : ℕ) : ℝ))
          (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ k)
      refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_)
        ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (M + (cW ℓ H : ℝ) + 3))
      · exact div_nonneg (by positivity) (pow_pos hL a).le
      · rw [inv_pow, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          (by have := hHM (i + ((a + 1 : ℕ) : ZMod n)); linarith) (pow_pos hL a).le
    · exact residue_series_expansion_holds n (ℓ : ℝ) (cW ℓ H : ℝ) (fun k => (s k : ℝ))
        (fun k => ((Mi k + hi k : ℕ) : ℝ)) hℓr (Nat.cast_nonneg _) (fun k => Nat.cast_nonneg _)
        hrec i
    · intro i j Gw hGw hw
      have h1 := hcut i j Gw hGw hw
      have h2 := hcost i
      have hpos : (0 : ℝ) ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 1) ^ 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_right h1 hpos
      have e : ((2 * Gw + (cW ℓ H : ℝ) + 3) * ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)
            + (H : ℝ) / ((ℓ : ℝ) - 1) ^ j) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1) ^ 2) =
          (2 * Gw + (cW ℓ H : ℝ) + 3) * (ℓ : ℝ) / (((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2))
            + (H : ℝ) * (ℓ : ℝ) / ((ℓ : ℝ) - 1) ^ (j + 2) := by
        have hL' := hL.ne'
        have hL2' := hL2.ne'
        rw [pow_add]
        field_simp
      rw [e] at h4
      have e2 : (s i : ℝ) * ℓ / ((ℓ : ℝ) - 1) ^ 2 = (s i : ℝ) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1) ^ 2) := by
        rw [mul_div_assoc]
      rw [e2] at h2
      linarith
end Formalism.RepresentationBoundsCohomology.N2
