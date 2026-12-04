-- Prove2me | Theorems.hex_38.hex_44.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassFunctionSumIntegral_mem_classGroupAt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral.mem_classGroupAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:58.08522+00:00
-- url     : https://prove2.me/theorems/3844ce04-a8f7-5542-a892-a97d655b6b93
-- title:
--   Class Function Sum Integral: mem class Group At
-- statement:
--   The Class Function Sum Integral construction uses the mem class Group At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ClassFunctionSumIntegral.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ClassFunctionSumIntegral.lean#L52-L63

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_3c.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ClassFunctionSumIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {K : Subgroup (GL (Fin V.rank) (Lev.EAf D))}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral.mem_classGroupAt (z : GA D V) (γ : GQ V) :
    γ ∈ classGroupAt V K ((finHom V).rangeRestrict z) ↔ Lev.finE V (z⁻¹ * (γ : GA D V) * z) ∈ K := by sorry
