-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEuler.indicator_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:04.614875+00:00
-- url     : https://prove2.me/submissions/c41e2b33-4ee0-4ef0-99cd-765b88979178

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
import Theorems.hex_c0.hex_4b.Thm_GlobalTheory_CompanionTheory_RSEuler_mem_units_iff
import Theorems.hex_6f.hex_8a.Thm_GroundTheory_Automorphic_GodementSection_hasSum_integral_finiteIdeleMeasure_of_invariant
import Theorems.hex_e4.hex_20.Thm_GroundTheory_Automorphic_GodementSection_integral_finiteIdele_prod_local_mul
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Automorphic_GodementSection_mem_units_iff_ord_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (adeleAt finUnitAt finUnitsAt intUnitsAtS intUnitsAt
  hasSum_integral_finiteIdeleMeasure_of_invariant integral_finiteIdele_prod_local_mul
  mem_units_iff_ord_eq_zero)
open scoped NumberField.AdeleRing ValuativeRel ENNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSEuler
theorem _root_.solution (S : Finset Pl) (G : ∀ v : Pl, (Qv v)ˣ → ℂ) :
    (finUnitsAt S ⁻¹' intUnitsAtS S).indicator (Gf S G) = Hf S G := by
  funext b
  by_cases h : ∀ v ∈ S, od b v = 0
  · rw [Set.indicator_of_mem ((mem_units_iff b).2 h), Hf, if_pos h]
  · rw [Set.indicator_of_notMem (fun h' => h ((mem_units_iff b).1 h')), Hf, if_neg h]
end GlobalTheory.CompanionTheory.RSEuler
