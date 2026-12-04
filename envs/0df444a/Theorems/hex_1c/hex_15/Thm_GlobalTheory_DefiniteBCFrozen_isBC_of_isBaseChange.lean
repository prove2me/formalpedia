-- Prove2me | Theorems.hex_1c.hex_15.Thm_GlobalTheory_DefiniteBCFrozen_isBC_of_isBaseChange
-- name    : GlobalTheory.DefiniteBCFrozen.isBC_of_isBaseChange
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:41:17.293276+00:00
-- url     : https://prove2.me/theorems/1c15fdf7-e932-5f60-9294-b8b9636a2a71
-- title:
--   Definite BCFrozen: is BC of is Base Change
-- statement:
--   The Definite BCFrozen construction uses the is BC of is Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeDefiniteOfCmDatumRecLaws.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeDefiniteOfCmDatumRecLaws.lean#L13-L23

import Mathlib
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.DefiniteBC
open GlobalTheory GlobalTheory.DefiniteBCFrozen
attribute [local instance] GlobalTheory.CuspRep.host_isCMField

theorem GlobalTheory.DefiniteBCFrozen.isBC_of_isBaseChange {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
    {B : NBC A} {j : ℕ} {π : B.AU j} {Pa : List (Part A.CG)}
    (h : GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeDistinctness.IsBaseChange B j π Pa) : SphericalInertData.IsBC N A B j π Pa := by sorry
