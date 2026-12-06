-- Prove2me | Theorems.hex_0e.hex_95.Thm_CrystallineSemistableComparison_Onto_stepA
-- name    : CrystallineSemistableComparison.Onto.stepA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:26:04.490435+00:00
-- url     : https://prove2.me/theorems/0e95e092-c44c-5ca0-b9b9-e0abb7a13f31
-- title:
--   Onto: step A
-- statement:
--   The Onto construction uses the step A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/StepA.lean#L16-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/StepA.lean#L16-L72

import Definitions.hex_f4.hex_20.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_ProperGenMap
import Definitions.hex_07.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_StepA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.Onto.stepA (hC : CupLaws) (P : HTPre l K) {M : Model l K} {d : ℕ} (S : Sq M (d + 1)) (hEt : Etale S.D.f)
    (r : E.Roots l) (v : S.Y.T 2) (hv : IsEtaleFirstChernUntwisted r S.D v) (e : Hdg S.Y.q 1 2) (he : IsDlogFirstChernClass S.Y.q (genD S.D) e)
    (c : S.P.T (2 + 2 * d)) (w : S.Y.T (2 * d)) (z : S.Y.T (2 + 2 * d)) (hz : S.Y.CupT v w z)
    (hcz : S.Y.toV _ (Model.pullT S.π S.hπ _ c) = S.Y.toV _ z) (A : ℕ) (Θ : Module.Dual K (Hdg S.P.q A (2 + 2 * d)))
    (hΘ : ∀ C, (pullH (Model.genMap S.π S.hπ) (Model.genMap_q S.π S.hπ) A _ C = 0 ∨ ∃ (a₀ n₀ : ℕ) (ha : 1 + a₀ = A)
      (hn : 2 + n₀ = 2 + 2 * d) (w : Hdg S.Y.q a₀ n₀),
        pullH (Model.genMap S.π S.hπ) (Model.genMap_q S.π S.hπ) A _ C = cupH S.Y.q ha hn e w) → Θ C = 0) :
    P.h S.P A (2 + 2 * d) (S.P.toV _ c) Θ = 0 := by sorry
