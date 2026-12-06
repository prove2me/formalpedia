-- Prove2me | Theorems.hex_10.hex_05.Thm_PositivityTheory_Rg_BcB_F_field_of
-- name    : PositivityTheory.Rg.BcB.F.field_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:47:29.171056+00:00
-- url     : https://prove2.me/theorems/10051a33-ae49-5f6b-a1c2-9f8a524977aa
-- title:
--   F: field of
-- statement:
--   The F construction uses the field of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/GalStepOfHyp.lean#L162-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/GalStepOfHyp.lean#L162-L166

import Mathlib
import Definitions.hex_df.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_BaseChangeIsobaricOf
import Definitions.hex_a4.hex_fc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_Clause3Asc
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_a8.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_GalStepOfHyp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem PositivityTheory.Rg.BcB.F.field_of (h75 : GlobalTheory.Published.GaloisRepOfPolarizedPair) (hW : WeightEx) (h0 : RegPart) (h1 : Strings) (h2 : CuspCsd)
    (h3 : AscIso) (h4 : ThetaAsc) (hT : ThetaOfCsd) (hS : SplitSat) (hG : GalStepOfHyp) (hL : LocRigid) (hP : PermSub) (hQ : PermSat)
    (hA : PreSplit) (hB : PreInert) : GlobalTheory.Published.BaseChangeIsobaric := by sorry
