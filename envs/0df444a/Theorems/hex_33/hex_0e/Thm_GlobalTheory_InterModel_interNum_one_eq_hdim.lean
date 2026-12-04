-- Prove2me | Theorems.hex_33.hex_0e.Thm_GlobalTheory_InterModel_interNum_one_eq_hdim
-- name    : GlobalTheory.InterModel.interNum_one_eq_hdim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:32:28.249668+00:00
-- url     : https://prove2.me/theorems/330e2229-6b39-557e-9fa5-38cf9653d21b
-- title:
--   Inter Model: inter Num one eq hdim
-- statement:
--   The Inter Model construction uses the inter Num one eq hdim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/InterNumConsEqCokernel.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/InterNumConsEqCokernel.lean#L25-L30

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]

theorem GlobalTheory.InterModel.interNum_one_eq_hdim (F : X.Modules) {M : LB X} (hM : M.IsLB) (σ : LB.Sec M)
    [Mono (cut F hM σ)] (hF : FiniteCohTwists k F)
    (h : ∀ n, 0 < n → Subsingleton (coh (cokernel (cut F hM σ)) n)) :
    interNum k F ![M] = hdim k (cokernel (cut F hM σ)) 0 := by sorry
