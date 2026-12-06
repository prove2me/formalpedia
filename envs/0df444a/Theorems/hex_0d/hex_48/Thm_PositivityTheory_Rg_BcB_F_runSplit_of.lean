-- Prove2me | Theorems.hex_0d.hex_48.Thm_PositivityTheory_Rg_BcB_F_runSplit_of
-- name    : PositivityTheory.Rg.BcB.F.runSplit_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:49.419495+00:00
-- url     : https://prove2.me/theorems/0d480fea-4b24-5454-bd63-ff44a22867e4
-- title:
--   F: run Split of
-- statement:
--   The F construction uses the run Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/GalStepOfHyp.lean#L148-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/GalStepOfHyp.lean#L148-L154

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

theorem PositivityTheory.Rg.BcB.F.runSplit_of (hW : WeightEx) (h0 : RegPart) (h1 : Strings) (h2 : CuspCsd) (h3 : StringCsd) (h : PreSplit) : RunSplit := by sorry
