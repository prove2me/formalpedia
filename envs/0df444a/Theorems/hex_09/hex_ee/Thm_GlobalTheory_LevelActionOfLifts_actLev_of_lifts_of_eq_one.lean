-- Prove2me | Theorems.hex_09.hex_ee.Thm_GlobalTheory_LevelActionOfLifts_actLev_of_lifts_of_eq_one
-- name    : GlobalTheory.LevelActionOfLifts.actLev_of_lifts_of_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:44:24.293352+00:00
-- url     : https://prove2.me/theorems/09ee20d0-3b19-56c3-ab62-e3b19b8a9d74
-- title:
--   Level Action Of Lifts: act Lev of lifts of eq one
-- statement:
--   The Level Action Of Lifts construction uses the act Lev of lifts of eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActLevOfLiftsOfEqOne.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActLevOfLiftsOfEqOne.lean#L76-L78

import Mathlib
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelActionOfLifts
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}

theorem GlobalTheory.LevelActionOfLifts.actLev_of_lifts_of_eq_one : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (G : Type) [Group G] (lev : G → (Dw.La →ₗ[𝓞 D.host.E] Dw.La)), 1 ≤ Dw.p + Dw.q → l.A = 1 → (∀ a, lev 1 a - a ∈ l.Mb • (⊤ : Submodule (𝓞 D.host.E) Dw.La)) → (∀ g h a, lev (g * h) a - lev g (lev h a) ∈ l.Mb • (⊤ : Submodule (𝓞 D.host.E) Dw.La)) → ActLev (Xo := Xo) c (fun g => (lev g, (LinearMap.id : Dw.La →ₗ[𝓞 D.host.E] Dw.La))) := by sorry
