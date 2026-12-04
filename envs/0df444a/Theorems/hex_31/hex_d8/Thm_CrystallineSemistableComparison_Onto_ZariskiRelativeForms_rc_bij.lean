-- Prove2me | Theorems.hex_31.hex_d8.Thm_CrystallineSemistableComparison_Onto_ZariskiRelativeForms_rc_bij
-- name    : CrystallineSemistableComparison.Onto.ZariskiRelativeForms.rc_bij
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:53:19.632725+00:00
-- url     : https://prove2.me/theorems/31d84b6a-b42c-5338-ab81-bce93cdb9915
-- title:
--   Zariski Relative Forms: rc bij
-- statement:
--   The Zariski Relative Forms construction uses the rc bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarRelOf.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/ZarRelOf.lean#L31-L46

import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_c6.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarRelOf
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.ZariskiRelativeForms
open AffineRelativeForms
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R)

theorem CrystallineSemistableComparison.Onto.ZariskiRelativeForms.rc_bij {U U' Q : ObjectProperty C} (hQ : Cosieve Q) (h : U' ≤ U)
    (hb : ∀ n, Function.Bijective ((resU F h).pull n))
    (hc : ∀ n, Function.Bijective ((resU F (U := U ⊓ Q) (V := U' ⊓ Q) fun T hT => And.intro (h T (And.left hT))
      (And.right hT)).pull n)) (n : ℕ) :
    Function.Bijective ((RC.res F hQ h).mapH n) := by sorry
