-- Prove2me | Theorems.hex_33.hex_6c.Thm_GlobalTheory_LiftDatComb_mk_conjI_eq_iff
-- name    : GlobalTheory.LiftDatComb.mk_conjI_eq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:33:35.142637+00:00
-- url     : https://prove2.me/theorems/336c2098-c5e5-5067-b1ac-cdbb126535fc
-- title:
--   Lift Dat Comb: mk conj I eq iff
-- statement:
--   The Lift Dat Comb construction uses the mk conj I eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelDatumConjugatePlacesLevelEqCharacters.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelDatumConjugatePlacesLevelEqCharacters.lean#L86-L89

import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
import Definitions.hex_72.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelDatumConjugatePlacesLevelEqCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftDatComb
open GlobalTheory.LiftLevel GlobalTheory.LiftDat
variable {D : D7}
open GlobalTheory.LiftLevel GlobalTheory.LiftDat
variable {D : D7}

theorem GlobalTheory.LiftDatComb.mk_conjI_eq_iff (P : Ideal (𝓞 D.host.E)) (x y : 𝓞 D.host.E) :
    Ideal.Quotient.mk (conjI P) x = Ideal.Quotient.mk (conjI P) y ↔
      Ideal.Quotient.mk P (GlobalTheory.SW.Lev.bar x) = Ideal.Quotient.mk P (GlobalTheory.SW.Lev.bar y) := by sorry
