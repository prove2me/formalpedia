-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_integral_eq_group_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:39.408011+00:00
-- url     : https://prove2.me/submissions/97b583c8-17a7-42a7-93be-aa78279851b8

import Mathlib
import Definitions.hex_49.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralEqGroupIntegral
import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_c6.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralEqGroupIntegralStatement
import Theorems.hex_d8.hex_69.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_main
import Theorems.hex_53.hex_d1.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_Ptw_main
import Theorems.hex_05.hex_6b.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ForS fun F _ _ _ _ _ _ ψ => ∀ (W₀ W' : GL (Fin 2) F → ℂ) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (s : ℂ), Φ ∈ LFS.SB F →
  ∀ p : Fˣ × Fˣ × GL (Fin 2) F, p.2.2 ∈ K2 F →
    iw (LFS.Wp ψ W₀ Φ) W' s p = ∫ g, Aq ψ W₀ W' Φ s (p, g) ∂LFS.hG ψ := by
  first | exact @GlobalTheory.CompanionTheory.GL2Unfolding.Ptw.main | exact GlobalTheory.CompanionTheory.GL2Unfolding.Ptw.main | (intros; apply GlobalTheory.CompanionTheory.GL2Unfolding.Ptw.main <;> assumption)
end _root_.GlobalTheory.T
