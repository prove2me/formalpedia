-- Prove2me | solution 1 for GlobalTheory.GoodMetric.PolyRep.ev_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:51.205931+00:00
-- url     : https://prove2.me/submissions/57b1ea7d-3021-4558-abe1-1ae810ea1668

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep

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
open MvPolynomial GlobalTheory.FlagBundle
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric
variable {ι : Type} {m : ι → ℕ}
open GlobalTheory.GoodMetric.PolyRep
namespace GlobalTheory.GoodMetric.PolyRep
theorem _root_.solution (τ : ι) {R : Type} [CommRing R] (A : Mat m R) : (proj m τ).ev A = A τ := by
  ext i j
  exact aeval_X (R := ℤ) (fun v : EntIx m => A v.1 v.2.1 v.2.2) ⟨τ, (i, j)⟩
end GlobalTheory.GoodMetric.PolyRep
