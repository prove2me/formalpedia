-- Prove2me | Theorems.hex_06.hex_ce.Thm_GlobalTheory_SplitCoord_UnipDual_right0
-- name    : GlobalTheory.SplitCoord.UnipDual.right0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:36:45.46976+00:00
-- url     : https://prove2.me/theorems/06ce3e80-96f9-54b3-8a96-61355cf09bfc
-- title:
--   Unip Dual: right0
-- statement:
--   The Unip Dual construction uses the right0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalOfGammaStabilizer.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalOfGammaStabilizer.lean#L44-L45

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_61.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalOfGammaStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.UnipDual
open GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.EmbChart
variable {R : Type} [Field R] {m : ℕ}
variable (K : Matrix (Fin m) (Fin m) R) (A : Matrix (Ix m) (Ix m) R)

theorem GlobalTheory.SplitCoord.UnipDual.right0 (x : Ix m) : (A * gamS K) x (i0 m) = - A x (i2 m) := by sorry
