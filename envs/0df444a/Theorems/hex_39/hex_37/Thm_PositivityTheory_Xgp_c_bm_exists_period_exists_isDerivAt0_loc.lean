-- Prove2me | Theorems.hex_39.hex_37.Thm_PositivityTheory_Xgp_c_bm_exists_period_exists_isDerivAt0_loc
-- name    : PositivityTheory.Xgp.c_bm_exists_period.exists_isDerivAt0_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:18.7442+00:00
-- url     : https://prove2.me/theorems/39373d07-3767-5de4-836f-9d1f1e24c5b0
-- title:
--   c bm exists period: exists is Deriv At0 loc
-- statement:
--   The c bm exists period construction uses the exists is Deriv At0 loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsIsDerivAt0Loc.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsIsDerivAt0Loc.lean#L14-L42

import Mathlib
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsIsDerivAt0Loc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
open GlobalTheory GlobalTheory.FibreDeriv GlobalTheory.VerticalDeriv

theorem PositivityTheory.Xgp.c_bm_exists_period.exists_isDerivAt0_loc {g : ℕ} {Z : Scheme.{0}} {B : Set (Fin g → ℂ)} {e : (Fin g → ℂ) → (Sp ℂ ⟶ Z)}
    (hol : IsHolTo B e) (hB : 0 ∈ B) (w : Fin g → ℂ) :
    ∃ v : Sp (DualNumber ℂ) ⟶ Z, IsDerivAt0 e w v := by sorry
