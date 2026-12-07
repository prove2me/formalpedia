-- Prove2me | Theorems.hex_32.hex_fb.Thm_GlobalTheory_CompanionTheory_RgBase_ScalFib_pi_two_map
-- name    : GlobalTheory.CompanionTheory.RgBase.ScalFib.pi_two_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:23.099019+00:00
-- url     : https://prove2.me/theorems/32fbb689-185c-5406-bf97-503bc6d7e55a
-- title:
--   Scal Fib: pi two map
-- statement:
--   The Scal Fib construction uses the pi two map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarFibrationFormula.lean#L72-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarFibrationFormula.lean#L72-L83

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_35.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramFibreMeasureLocal
import Definitions.hex_c0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanBinaryGramDensity
import Definitions.hex_83.hex_c8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneFiberMeasureBlockExtension
import Definitions.hex_80.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarFibrationFormula
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBase GlobalTheory.CompanionTheory.RgBase.ScalFib

theorem GlobalTheory.CompanionTheory.RgBase.ScalFib.pi_two_map {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] (lam : Measure R) [SigmaFinite lam]
    (u : R) {ρ : ℝ≥0} (h : lam.map (fun y => u * y) = ρ • lam) :
    (Measure.pi fun _ : Fin 2 => lam).map (fun p k => u * p k) =
      (ρ * ρ) • Measure.pi fun _ : Fin 2 => lam := by sorry
