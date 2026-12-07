-- Prove2me | Theorems.hex_1c.hex_36.Thm_PositivityTheory_Rg_BcB_One_fieldN_of
-- name    : PositivityTheory.Rg.BcB.One.fieldN_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:17:22.405145+00:00
-- url     : https://prove2.me/theorems/1c364b6e-eac9-5a8f-99c0-7ad441ebe48b
-- title:
--   One: field N of
-- statement:
--   The One construction uses the field N of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/FieldNOf.lean#L52-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/FieldNOf.lean#L52-L81

import Mathlib
import Definitions.hex_72.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_SplitSatPre
import Definitions.hex_87.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_FieldNOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.One
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.PfBCI

theorem PositivityTheory.Rg.BcB.One.fieldN_of (hR : RunFin) (hS : FullSat) (hT : FullTheta) (hW : WeightEx) (h1 : Strings) (h2 : CuspCsd)
    (hL : LocRigid) (hP : PermSub) : PositivityTheory.Rg.BcN.BaseChangeIsobaricN := by sorry
