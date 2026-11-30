-- Prove2me | Theorems.hex_17.hex_8a.Thm_GlobalTheory_AnPer_Charts_mp_Oc
-- name    : GlobalTheory.AnPer.Charts.mp_Oc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:52:19.862051+00:00
-- url     : https://prove2.me/theorems/178ac3c9-489e-5322-99ec-ebd30f45d1ac
-- title:
--   Charts: mp Oc
-- statement:
--   The Charts construction uses the mp Oc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EllFamNontrivial.lean#L277-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EllFamNontrivial.lean#L277-L277

import Mathlib
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FderivFnCongr
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommAlgFunctorCoboundaryZeroMemCocyclesOne
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TopologicalSpace Filter Topology
open GlobalTheory GlobalTheory.AnPer
open CategoryTheory GlobalTheory.CatCoh
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
open GlobalTheory.AnPer.Charts
variable {F : Fam I g Λ} (K : Charts F)
variable {K}
attribute [instance] Obj.ring Obj.alg

theorem GlobalTheory.AnPer.Charts.mp_Oc {T T' : K.Obj} (f : T ⟶ T') : mp K.Oc f = f.φ := by sorry
