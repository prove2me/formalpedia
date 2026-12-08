-- Prove2me | Theorems.hex_1d.hex_db.Thm_GlobalTheory_SplitLinUnram_infPart_e
-- name    : GlobalTheory.SplitLinUnram.infPart_e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:33:16.302103+00:00
-- url     : https://prove2.me/theorems/1ddb92dc-6834-5d55-ae30-1829124d8f47
-- title:
--   Split Lin Unram: inf Part e
-- statement:
--   The Split Lin Unram construction uses the inf Part e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalCharacterIsUnramifiedOfHeckeUnram.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceLocalCharacterIsUnramifiedOfHeckeUnram.lean#L33-L38

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceSectionAddComplementMul
import Definitions.hex_1e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalCharacterIsUnramifiedOfHeckeUnram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.SplitWeil ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinUnram
open GlobalTheory.SplitLinAt
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SplitLinUnram.infPart_e (p : SplitPt D k) : infPart D p.e = 0 := by sorry
