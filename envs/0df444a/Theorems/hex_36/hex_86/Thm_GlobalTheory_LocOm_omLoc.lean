-- Prove2me | Theorems.hex_36.hex_86.Thm_GlobalTheory_LocOm_omLoc
-- name    : GlobalTheory.LocOm.omLoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:36:25.275579+00:00
-- url     : https://prove2.me/theorems/36867239-8ebf-5a5f-8d03-e45cd975f1bb
-- title:
--   Loc Om: om Loc
-- statement:
--   The Loc Om construction uses the om Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilDatumLocalModelFormula.lean#L17-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeilDatumLocalModelFormula.lean#L17-L47

import Mathlib
import Definitions.hex_2f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LawLoc
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExistsStatement
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSplitLocalModelBySupportedPairStatement
import Definitions.hex_4a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilVacuumLocalModelIntegralMatrixPairStatement
import Definitions.hex_98.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearLawLocalModelMulClosedStatement
import Definitions.hex_ad.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearLawLocalModelInvStatement
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLocalComponentsOneMulInvStatement
import Definitions.hex_26.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitLocalSupportedScalarComponentStatement
import Definitions.hex_9d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsScalarPreservesIntegralMatricesSubstStatement
import Definitions.hex_9c.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumLocalModelFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.LocOm
open GlobalTheory GlobalTheory.LocOm

theorem GlobalTheory.LocOm.omLoc : ∀ (D : D7), OmLoc D := by sorry
