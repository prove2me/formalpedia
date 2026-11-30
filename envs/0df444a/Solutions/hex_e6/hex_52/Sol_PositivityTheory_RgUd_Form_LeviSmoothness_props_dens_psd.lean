-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.props.dens_psd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:48:14.036194+00:00
-- url     : https://prove2.me/submissions/6e3021a1-03c6-4bcb-b18c-78de25f9ae35

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Definitions.hex_0c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPsdIsotropicRadicalStatement
import Definitions.hex_93.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_TwistedKernels_TwKerColElStable
import Theorems.hex_d9.hex_15.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_props_colInv
import Theorems.hex_da.hex_af.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_props_isLat_sup
import Theorems.hex_22.hex_ef.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_props_form_avg_self
import Theorems.hex_d3.hex_60.Thm_PositivityTheory_RgUd_Form_U_Atom_form_avg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.props
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.U.Atom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.props
theorem _root_.solution (hB : Lv ψ h π s B) {A₀ : AddSubgroup (Fin (m + 1) → k)} (hA₀ : IsLat A₀) {B' : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hD : IsDens ψ h π A₀ B B') : IsPsd B' := by
  refine ⟨fun v w => ?_, fun v => ?_⟩
  · obtain ⟨A₁, hA₁, -, e₁⟩ := hD v w
    obtain ⟨A₂, hA₂, -, e₂⟩ := hD w v
    have hA := isLat_sup hA₁ hA₂
    rw [e₁ _ hA le_sup_left, e₂ _ hA le_sup_right,
      form_avg h π ψ hB.cont hB.smooth B (colInv hB) (xi0 k m) hA w v, hB.psd.1 (avg ψ h π (xi0 k m) (A₁ ⊔ A₂) v) w,
      map_mul, map_natCast]
  · obtain ⟨A₁, hA₁, -, e₁⟩ := hD v v
    rw [e₁ _ hA₁ le_rfl, form_avg_self hB _ hA₁ v]
    rw [show ((A₀.relIndex A₁ : ℕ) : ℂ) = ((A₀.relIndex A₁ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hB.psd.2 _)
end PositivityTheory.RgUd.Form.LeviSmoothness.props
