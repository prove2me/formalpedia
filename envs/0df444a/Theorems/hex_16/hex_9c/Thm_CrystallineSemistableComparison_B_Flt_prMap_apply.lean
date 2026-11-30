-- Prove2me | Theorems.hex_16.hex_9c.Thm_CrystallineSemistableComparison_B_Flt_prMap_apply
-- name    : CrystallineSemistableComparison.B.Flt.prMap_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:01.66834+00:00
-- url     : https://prove2.me/theorems/169ce689-082b-5b16-bc2f-b6f63dafbf6c
-- title:
--   Flt: pr Map apply
-- statement:
--   The Flt construction uses the pr Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/XSmulSucc.lean#L93-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/XSmulSucc.lean#L93-L93

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Polynomial
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open CH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
open CrystallineSemistableComparison.B.Flt
variable {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)

theorem CrystallineSemistableComparison.B.Flt.prMap_apply {T T' : C} (φ : T ⟶ T') (x : Φ.Pr T) (r : ℕ) : (Φ.prMap φ x r).1 = (F.map φ).hom (x r).1 := by sorry
