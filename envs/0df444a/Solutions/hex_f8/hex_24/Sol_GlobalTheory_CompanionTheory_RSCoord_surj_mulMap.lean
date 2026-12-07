-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSCoord.surj_mulMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:35:46.961245+00:00
-- url     : https://prove2.me/submissions/f8923405-1a4a-4368-854c-86235063524a

import Mathlib
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_15.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingBottomRowOrbits
import Theorems.hex_7f.hex_90.Thm_GroundTheory_Automorphic_Reduction_exists_adelicBorel_mul_maxCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact adelicBorel)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSCoord
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSCoord
theorem _root_.solution : Function.Surjective (HaarSK.mulMap (adelicBorel : Subgroup G2) (maxCompact : Subgroup G2)) := by
  intro g
  obtain ⟨b, hb, k, hk, rfl⟩ := Reduction.exists_adelicBorel_mul_maxCompact g
  exact ⟨(⟨b, hb⟩, ⟨k, hk⟩), rfl⟩
end GlobalTheory.CompanionTheory.RSCoord
