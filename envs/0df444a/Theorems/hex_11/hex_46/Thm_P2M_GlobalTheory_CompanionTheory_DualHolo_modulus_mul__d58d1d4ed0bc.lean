-- Prove2me | Theorems.hex_11.hex_46.Thm_P2M_GlobalTheory_CompanionTheory_DualHolo_modulus_mul__d58d1d4ed0bc
-- name    : P2M_GlobalTheory_CompanionTheory_DualHolo_modulus_mul__d58d1d4ed0bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:27:57.602826+00:00
-- url     : https://prove2.me/theorems/1146a720-a277-516b-876a-6a1bbe5f634a
-- title:
--   P2 M Global Theory Companion Theory Dual Holo modulus mul  d58d1d4ed0bc: P2 M Global Theory Companion Theory Dual Holo modulus mul  d58d1d4ed0bc
-- statement:
--   The P2 M Global Theory Companion Theory Dual Holo modulus mul  d58d1d4ed0bc construction uses the P2 M Global Theory Companion Theory Dual Holo modulus mul  d58d1d4ed0bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnZetaGL3GL2Dual.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnZetaGL3GL2Dual.lean#L35-L39

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_eb.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalfStatement
import Definitions.hex_34.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableModulusPowOnBoundedUnitsStatement
import Definitions.hex_e2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWhittakerIwasawaCoordinatesStatement
import Definitions.hex_cb.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDualRankinSelbergIntegrandStatement
import Definitions.hex_9b.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnZetaGL3GL2Dual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHolo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem P2M_GlobalTheory_CompanionTheory_DualHolo_modulus_mul__d58d1d4ed0bc (a b : Fˣ) :
    (modulus ((a * b : Fˣ) : F) : ℝ) = (modulus (a : F) : ℝ) * (modulus (b : F) : ℝ) := by sorry

alias «GlobalTheory».«CompanionTheory».«DualHolo».«modulus_mul'» := P2M_GlobalTheory_CompanionTheory_DualHolo_modulus_mul__d58d1d4ed0bc
