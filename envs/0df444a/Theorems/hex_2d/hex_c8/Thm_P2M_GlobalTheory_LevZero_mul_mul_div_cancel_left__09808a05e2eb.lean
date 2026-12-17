-- Prove2me | Theorems.hex_2d.hex_c8.Thm_P2M_GlobalTheory_LevZero_mul_mul_div_cancel_left__09808a05e2eb
-- name    : P2M_GlobalTheory_LevZero_mul_mul_div_cancel_left__09808a05e2eb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:19:48.663811+00:00
-- url     : https://prove2.me/theorems/2dc8dfa7-75ec-5df5-a94c-3d08f58f1ffe
-- title:
--   P2 M Global Theory Lev Zero mul mul div cancel left  09808a05e2eb: P2 M Global Theory Lev Zero mul mul div cancel left  09808a05e2eb
-- statement:
--   The P2 M Global Theory Lev Zero mul mul div cancel left  09808a05e2eb construction uses the P2 M Global Theory Lev Zero mul mul div cancel left  09808a05e2eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulMulDivCancelLeft.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MulMulDivCancelLeft.lean#L36-L37

import Mathlib
import Definitions.hex_9a.hex_72.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacedBy
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_db.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineOfGlued
import Definitions.hex_eb.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulMulDivCancelLeft
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam GlobalTheory.Core.Mi ValuativeRel
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Mi.LatMatch
noncomputable section
open GlobalTheory GlobalTheory.LevZero

theorem P2M_GlobalTheory_LevZero_mul_mul_div_cancel_left__09808a05e2eb {k : Type} [Field k] {c : k} (hc : c ≠ 0) (P X : k) : c * P * (X / c) = P * X := by sorry

alias «GlobalTheory».«LevZero».«mul_mul_div_cancel_left'» := P2M_GlobalTheory_LevZero_mul_mul_div_cancel_left__09808a05e2eb
