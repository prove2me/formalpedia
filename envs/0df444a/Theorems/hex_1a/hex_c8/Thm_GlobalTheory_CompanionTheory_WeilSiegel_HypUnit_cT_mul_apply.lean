-- Prove2me | Theorems.hex_1a.hex_c8.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypUnit_cT_mul_apply
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypUnit.cT_mul_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:19:11.602338+00:00
-- url     : https://prove2.me/theorems/1ac88f1b-85fa-50a0-9b7e-88e0b6a51dee
-- title:
--   Hyp Unit: c T mul apply
-- statement:
--   The Hyp Unit construction uses the c T mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMovingUnitVector.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryMovingUnitVector.lean#L137-L141

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_75.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMovingUnitVector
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypUnit
variable {K : Type} [CommRing K] {M : ℕ}
variable (s : K →+* K) (A : Matrix (Fin M) (Fin M) K)

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypUnit.cT_mul_apply (H C : Matrix (Fin M) (Fin M) K) (i j : Fin M) :
    (Formalism.UG.cT s C * H * C) i j = hform s H (fun k => C k i) (fun k => C k j) := by sorry
