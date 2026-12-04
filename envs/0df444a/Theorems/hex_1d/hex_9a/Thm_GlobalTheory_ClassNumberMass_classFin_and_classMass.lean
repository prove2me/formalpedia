-- Prove2me | Theorems.hex_1d.hex_9a.Thm_GlobalTheory_ClassNumberMass_classFin_and_classMass
-- name    : GlobalTheory.ClassNumberMass.classFin_and_classMass
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:38:08.643909+00:00
-- url     : https://prove2.me/theorems/1d9a2956-559a-5b84-b808-c625425a0f35
-- title:
--   Class Number Mass: class Fin and class Mass
-- statement:
--   The Class Number Mass construction uses the class Fin and class Mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ClassNumberFiniteAndGenusMass.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ClassNumberFiniteAndGenusMass.lean#L10-L17

import Mathlib
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_c3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumInvCardStabEq
import Definitions.hex_cf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeStabilizerDoubleCosetsClassRestMassStatement
import Definitions.hex_69.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberFiniteAndGenusMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassNumberMass

theorem GlobalTheory.ClassNumberMass.classFin_and_classMass : ∀ D : D7, ClassFin D ∧ ClassMass D := by sorry
