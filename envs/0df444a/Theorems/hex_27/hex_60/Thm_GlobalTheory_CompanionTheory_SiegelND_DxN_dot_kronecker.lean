-- Prove2me | Theorems.hex_27.hex_60.Thm_GlobalTheory_CompanionTheory_SiegelND_DxN_dot_kronecker
-- name    : GlobalTheory.CompanionTheory.SiegelND.DxN.dot_kronecker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:06:05.724435+00:00
-- url     : https://prove2.me/theorems/276040bc-3a9e-51b3-82ee-691089d2b604
-- title:
--   Dx N: dot kronecker
-- statement:
--   The Dx N construction uses the dot kronecker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicMeasureEulerProductDecomposition.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicMeasureEulerProductDecomposition.lean#L31-L43

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsLocalApproximateIdentity
import Definitions.hex_e0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SelfDualTransport
import Definitions.hex_38.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicMeasureEulerProductDecomposition
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.DxN
open MeasureTheory
open scoped Matrix Kronecker

theorem GlobalTheory.CompanionTheory.SiegelND.DxN.dot_kronecker {K R A ι : Type} [CommRing K] [CommRing R] [Fintype A] [DecidableEq A] [Fintype ι]
    (f : K →+* R) (T : Matrix ι ι K) (u v : A × ι → R) :
    u ⬝ᵥ (((1 : Matrix A A K) ⊗ₖ T).map f *ᵥ v) =
      ∑ a, (fun p => u (a, p)) ⬝ᵥ (T.map f *ᵥ fun p => v (a, p)) := by sorry
