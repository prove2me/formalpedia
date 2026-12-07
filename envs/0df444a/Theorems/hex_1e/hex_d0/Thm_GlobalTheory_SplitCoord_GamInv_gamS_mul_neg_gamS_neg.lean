-- Prove2me | Theorems.hex_1e.hex_d0.Thm_GlobalTheory_SplitCoord_GamInv_gamS_mul_neg_gamS_neg
-- name    : GlobalTheory.SplitCoord.GamInv.gamS_mul_neg_gamS_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:33:44.495349+00:00
-- url     : https://prove2.me/theorems/1ed078bd-2f7d-5046-9090-8f1fd46c0974
-- title:
--   Gam Inv: gam S mul neg gam S neg
-- statement:
--   The Gam Inv construction uses the gam S mul neg gam S neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetSplitCoordGamma.lean#L42-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetSplitCoordGamma.lean#L42-L63

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_5e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetSplitCoordGamma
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
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GamInv
open GlobalTheory.SplitCoord
attribute [local instance] uniqueFirstBlockThree uniqueLastBlockThree

theorem GlobalTheory.SplitCoord.GamInv.gamS_mul_neg_gamS_neg {R : Type} [Field R] {m : ℕ} (K L : Matrix (Fin m) (Fin m) R) (h : K * L = 1) :
    gamS K * (-gamS (-L)) = 1 := by sorry
