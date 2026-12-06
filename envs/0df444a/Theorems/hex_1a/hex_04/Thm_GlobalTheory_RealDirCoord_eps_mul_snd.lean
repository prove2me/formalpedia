-- Prove2me | Theorems.hex_1a.hex_04.Thm_GlobalTheory_RealDirCoord_eps_mul_snd
-- name    : GlobalTheory.RealDirCoord.eps_mul_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:08:11.813869+00:00
-- url     : https://prove2.me/theorems/1a04780d-5c8c-514b-88f4-2c598005242e
-- title:
--   Real Dir Coord: eps mul snd
-- statement:
--   The Real Dir Coord construction uses the eps mul snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordsRealFamilyArchimedeanLinear.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxCoordsRealFamilyArchimedeanLinear.lean#L42-L43

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_a2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsRealFamilyArchimedeanLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory GlobalTheory.RealDirCoord

theorem GlobalTheory.RealDirCoord.eps_mul_snd {F : Type} [Field F] [NumberField F] (x : AF F) :
    (pairA F 0 1 * x).2 = x.2 := by sorry
