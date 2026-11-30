-- Prove2me | Theorems.hex_18.hex_ad.Thm_CrystallineSemistableComparison_RelDim_eq_top
-- name    : CrystallineSemistableComparison.RelDim.eq_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:15.975365+00:00
-- url     : https://prove2.me/theorems/18ad2e4c-2802-4b22-965b-409ae0c651e2
-- title:
--   Rel Dim: eq top
-- statement:
--   The Rel Dim construction uses the eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/RelDim.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/RelDim.lean#L15-L24

import Mathlib
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open CrystallineSemistableComparison
open CrystallineSemistableComparison.RelDim
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))

theorem CrystallineSemistableComparison.RelDim.eq_top {U : (Spec (CommRingCat.of K)).Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) {x : X} (hx : x ∈ V) :
    U = ⊤ := by sorry
