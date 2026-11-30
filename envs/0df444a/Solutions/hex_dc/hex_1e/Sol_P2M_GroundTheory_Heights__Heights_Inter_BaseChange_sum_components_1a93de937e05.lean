-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sum_components_1a93de937e05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:01:36.224248+00:00
-- url     : https://prove2.me/submissions/aaa1ede6-bfe0-426b-ad5a-c9bec94105fd

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Theorems.hex_52.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comps_finite_e23b3d7c31fe
import Theorems.hex_18.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_mem_comps_of_divCycle_ne_zero_036effa1e856
import Theorems.hex_53.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_cast_finsum_mem_d1691776b6f2
import Theorems.hex_6f.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comps_descend_ec0e6b41a67c
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_19.hex_50.Thm_ReciprocityTheory_AnForm_R_comap_of_mem_minimalPrimes_extC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open BaseChange
open GroundTheory.Heights₂.Heights.Inter.BaseChange
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.BaseChange
theorem _root_.solution {P0 : Ideal (MRing ι ℚ)} {e : ℕ} (hP : IsProjVarQ P0 (e + 1))
    {s : MRing ι ℚ} (hsP : s ∉ P0)
    (hm : ∀ W ∈ comps P0 s, ∀ Wa ∈ (extC W).minimalPrimes,
      NumbersDVR.divCycle P0 s W = ∑ᶠ Z ∈ (extC P0).minimalPrimes, NumbersDVR.divCycle Z (sC s) Wa)
    (F : Ideal (MRing ι ℂ) → ℝ) :
    ∑ᶠ Z ∈ (extC P0).minimalPrimes, ∑ᶠ Wa ∈ comps Z (sC s),
        (NumbersDVR.divCycle Z (sC s) Wa : ℝ) * F Wa =
      ∑ᶠ W ∈ comps P0 s, (NumbersDVR.divCycle P0 s W : ℝ) * ∑ᶠ Wa ∈ (extC W).minimalPrimes, F Wa := by
  set M := (extC P0).minimalPrimes with hMdef
  set V := ⋃ Z ∈ M, comps Z (sC s) with hVdef
  have hM : M.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have hV : V.Finite := hM.biUnion fun Z _ => comps_finite Z (sC s)
  have hL : ∀ Z ∈ M, ∑ᶠ Wa ∈ comps Z (sC s), (NumbersDVR.divCycle Z (sC s) Wa : ℝ) * F Wa =
      ∑ᶠ Wa ∈ V, (NumbersDVR.divCycle Z (sC s) Wa : ℝ) * F Wa := by
    intro Z hZ
    refine finsum_mem_inter_support_eq' _ _ _ fun Wa hWa => ⟨fun h => Set.mem_biUnion hZ h, fun _ => ?_⟩
    refine mem_comps_of_divCycle_ne_zero fun h0 => ?_
    apply Function.mem_support.mp hWa
    simp [h0]
  rw [finsum_mem_congr rfl hL, finsum_mem_comm _ hM hV]
  have hR : ∀ W ∈ comps P0 s, (NumbersDVR.divCycle P0 s W : ℝ) * ∑ᶠ Wa ∈ (extC W).minimalPrimes, F Wa =
      ∑ᶠ Wa ∈ (extC W).minimalPrimes, ∑ᶠ Z ∈ M, (NumbersDVR.divCycle Z (sC s) Wa : ℝ) * F Wa := by
    intro W hW
    rw [mul_finsum_mem' _ _ (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)]
    refine finsum_mem_congr rfl fun Wa hWa => ?_
    rw [hm W hW Wa hWa, cast_finsum_mem hM, finsum_mem_mul' _ _ hM]
  have hdisj : (comps P0 s).PairwiseDisjoint fun W => (extC W).minimalPrimes := by
    intro W1 h1 W2 h2 hne
    refine Set.disjoint_left.mpr fun Wa ha hb => hne ?_
    have : W1.IsPrime := h1.1.1.1
    have : W2.IsPrime := h2.1.1.1
    rw [← ReciprocityTheory.AnForm.R.comap_of_mem_minimalPrimes_extC W1 Wa ha,
      ReciprocityTheory.AnForm.R.comap_of_mem_minimalPrimes_extC W2 Wa hb]
  rw [finsum_mem_congr rfl hR, ← finsum_mem_biUnion
    (f := fun Wa => ∑ᶠ Z ∈ M, (NumbersDVR.divCycle Z (sC s) Wa : ℝ) * F Wa) hdisj
    (comps_finite P0 s) fun W _ => Ideal.finite_minimalPrimes_of_isNoetherianRing _ _]
  refine finsum_mem_inter_support_eq' _ _ _ fun Wa hWa => ?_
  obtain ⟨Z, hZ, hZW⟩ := exists_ne_zero_of_finsum_mem_ne_zero (Function.mem_support.mp hWa)
  have hWaZ : Wa ∈ comps Z (sC s) := mem_comps_of_divCycle_ne_zero fun h0 => hZW (by simp [h0])
  obtain ⟨h1, h2⟩ := comps_descend hP hsP hZ hWaZ
  exact ⟨fun _ => Set.mem_biUnion h1 h2, fun _ => Set.mem_biUnion hZ hWaZ⟩
end GroundTheory.Heights₂.Heights.Inter.BaseChange
