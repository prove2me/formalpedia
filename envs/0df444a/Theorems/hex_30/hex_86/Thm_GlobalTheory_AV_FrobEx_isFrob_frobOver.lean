-- Prove2me | Theorems.hex_30.hex_86.Thm_GlobalTheory_AV_FrobEx_isFrob_frobOver
-- name    : GlobalTheory.AV.FrobEx.isFrob_frobOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:19:07.237237+00:00
-- url     : https://prove2.me/theorems/3086d01d-aa82-5d5e-8004-e1b733d67e6a
-- title:
--   Frob Ex: is Frob frob Over
-- statement:
--   The Frob Ex construction uses the is Frob frob Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobOverPtOver.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobOverPtOver.lean#L33-L39

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat
import Definitions.hex_60.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobOverPtOver
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_28.hex_34.Thm_GlobalTheory_SS_FrobModel_frobG_frobOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.AV GlobalTheory.AV.AbVar
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry Limits MonObj GlobalTheory.Published.AbVarRed GlobalTheory.SS.FrobModel
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.FrobEx

theorem GlobalTheory.AV.FrobEx.isFrob_frobOver (K : Type) [Field K] [Fintype K] (A : AbVar K) :
    letI : IsMonHom (frobOver A.X) := (frobG_frobOver A.X).1
    IsFrob (A := A) (Hom.mk (frobOver A.X)) := by sorry
