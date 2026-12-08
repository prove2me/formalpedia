-- Prove2me | Theorems.hex_20.hex_13.Thm_GlobalTheory_Asc_FamilyModel_strip_stable
-- name    : GlobalTheory.Asc.FamilyModel.strip_stable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:46:56.170681+00:00
-- url     : https://prove2.me/theorems/20130329-2a04-5495-84f2-7298c0e163e9
-- title:
--   Family Model: strip stable
-- statement:
--   The Family Model construction uses the strip stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/GenInhabited.lean#L202-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/GenInhabited.lean#L202-L205

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_02.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjBesselCharacterIsUnfoldingThetaFunctionOfGra
import Definitions.hex_25.hex_39.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_GenInhabited
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Asc GlobalTheory.Asc.FamilyModel
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.ConjWeil
variable {D : D7}

theorem GlobalTheory.Asc.FamilyModel.strip_stable (W : HSp D) (R : Subgroup (GA D W)) (C : Set (GA D W)) {h r b : GA D W} (hh : h ∈ strip W R C) (hr : r ∈ R)
    (hb : b ∈ GfC W) : r * h * b ∈ strip W R C := by sorry
