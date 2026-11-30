-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.Ex.avg_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:08:28.241225+00:00
-- url     : https://prove2.me/submissions/1e0b470b-ccb3-443e-80f2-218082b6f193

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_aa.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockHomomorphism
import Definitions.hex_3e.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_BlockContinuity_ContinuousBlkAt
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.Ex
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.Ex
theorem _root_.solution (hherm : ∀ v w, B w v = starRingEnd ℂ (B v w))
    (hsa : ∀ (ξ : Fin (m + 1) → k) (A : AddSubgroup (Fin (m + 1) → k)), IsLat A → ∀ v w,
      B (avg ψ h π ξ A v) w = B (avg ψ h π ξ A v) (avg ψ h π ξ A w))
    (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (x w : V) :
    B (avg ψ h π ξ A x) w = B x (avg ψ h π ξ A w) := by
  calc B (avg ψ h π ξ A x) w = B (avg ψ h π ξ A x) (avg ψ h π ξ A w) := hsa ξ A hA x w
    _ = starRingEnd ℂ (B (avg ψ h π ξ A w) (avg ψ h π ξ A x)) := hherm _ _
    _ = starRingEnd ℂ (B (avg ψ h π ξ A w) x) := by rw [← hsa ξ A hA w x]
    _ = B x (avg ψ h π ξ A w) := (hherm _ _).symm
end PositivityTheory.RgUd.Form.LeviSmoothness.Ex
