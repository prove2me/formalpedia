-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Iwa.partner_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:29.307359+00:00
-- url     : https://prove2.me/submissions/ebdd6e8f-29d1-4785-bf08-734d0b7be56e

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_1c.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicPrimitiveVectorCompactRescaleStatement
import Definitions.hex_12.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramOrbitCompactRepresentativeStatement
import Definitions.hex_b7.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicAndBlockOneNondegenerateStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_d8.hex_f3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicUnitaryStabilizerCocompact
import Theorems.hex_d7.hex_90.Thm_GlobalTheory_CompanionTheory_SW_Iwa_hform_sub_right
import Theorems.hex_44.hex_1c.Thm_GlobalTheory_CompanionTheory_SW_Iwa_hform_smul_right
import Theorems.hex_ec.hex_a7.Thm_GlobalTheory_CompanionTheory_SW_Iwa_hform_sub_left
import Theorems.hex_b4.hex_ba.Thm_GlobalTheory_CompanionTheory_SW_Iwa_hform_smul_left
import Theorems.hex_81.hex_45.Thm_GlobalTheory_CompanionTheory_SW_Iwa_hform_conj
import Theorems.hex_f3.hex_f6.Thm_GlobalTheory_CompanionTheory_SW_Iwa_hform_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Iwa
variable {K : Type} [CommRing K] {N : ℕ}
namespace GlobalTheory.CompanionTheory.SW.Iwa
theorem _root_.solution (s : K →+* K) (L Li : Matrix (Fin N) (Fin N) K) (half : K)
    (hs : ∀ x, s (s x) = x) (hL : ∀ i j, s (L j i) = L i j) (hLi : Li * L = 1)
    (hh : s half = half) (h2 : 2 * half = 1) (z w : Fin N → K) (hw : hform s L w w = 0)
    (hz : z ⬝ᵥ w = 1) :
    hform s L w (partner s L Li half z w) = 1 ∧ hform s L (partner s L Li half z w) w = 1 ∧
      hform s L (partner s L Li half z w) (partner s L Li half z w) = 0 := by
  set u := dualV s Li z with hu
  set A := hform s L u u with hA
  have huw : hform s L u w = 1 := by rw [hu, hform_dual s L Li hs hLi, hz]
  have hwu : hform s L w u = 1 := by rw [← hform_conj s L hs hL u w, huw, map_one]
  have hsA : s A = A := hform_conj s L hs hL u u
  have hc : s (half * A) = half * A := by rw [map_mul, hh, hsA]
  have hp : partner s L Li half z w = u - (half * A) • w := rfl
  have e1 : hform s L w (u - (half * A) • w) = 1 := by
    rw [hform_sub_right, hform_smul_right, hwu, hw]; ring
  have e2 : hform s L (u - (half * A) • w) w = 1 := by
    rw [hform_sub_left, hform_smul_left, huw, hw]; ring
  have e3 : hform s L u (u - (half * A) • w) = A - half * A := by
    rw [hform_sub_right, hform_smul_right, huw, ← hA]; ring
  rw [hp]
  refine ⟨e1, e2, ?_⟩
  rw [hform_sub_left, hform_smul_left, e1, e3, hc]
  linear_combination (-A) * h2
end GlobalTheory.CompanionTheory.SW.Iwa
