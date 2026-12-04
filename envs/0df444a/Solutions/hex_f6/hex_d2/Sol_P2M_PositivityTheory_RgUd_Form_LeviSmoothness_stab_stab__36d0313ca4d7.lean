-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_stab__36d0313ca4d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:52.791759+00:00
-- url     : https://prove2.me/submissions/39a2ebf3-f4ce-4619-bd49-4db4b8a3c96b

import Definitions.hex_bf.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_ExistsBallPf
import Definitions.hex_0a.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_ConjCircleEqOne
import Definitions.hex_41.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_VmvMulVecApply
import Definitions.hex_d0.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_Stab
import Theorems.hex_0d.hex_01.Thm_P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_key__2cef06e30391
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f9.hex_39.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_stab_ann_anti
import Theorems.hex_31.hex_4e.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_stab_exists_ball_pf
import Theorems.hex_48.hex_5f.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_stab_exists_big_pf
import Theorems.hex_1c.hex_d2.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_stab_good_nbhd_pf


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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.stab
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.stab
theorem _root_.solution (hB : Lv ψ h π s B) (K : Subgroup (GL (Fin (m + 1)) k)) (hK : IsOpen (K : Set (GL (Fin (m + 1)) k)))
    {A₀ : AddSubgroup (Fin (m + 1) → k)} (hA₀ : IsLat A₀) :
    ∃ A₁, IsLat A₁ ∧ A₀ ≤ A₁ ∧ ∀ v w, FixK (by omega) π K v → FixK (by omega) π K w → ∀ A, IsLat A → A₁ ≤ A →
      ((A₀.relIndex A : ℕ) : ℂ) * B (avg ψ h π (xi0 k m) A v) w =
        ((A₀.relIndex A₁ : ℕ) : ℂ) * B (avg ψ h π (xi0 k m) A₁ v) w := by
  obtain ⟨D, hD, hDK⟩ := good_nbhd_pf K hK
  obtain ⟨A₁, hA₁, h01, hA₁D⟩ := exists_big_pf hB.cont hB.ne D hD hA₀
  refine ⟨A₁, hA₁, h01, fun v w hv hw A hA h1A => ?_⟩
  obtain ⟨r, hAr, hr⟩ := exists_ball_pf hA
  rw [key' hB K D hDK hA₀ hA (h01.trans h1A) (fun x hx => hA₁D (ann_anti h1A hx)) r hAr hr v w hv hw,
    key' hB K D hDK hA₀ hA₁ h01 hA₁D r (h1A.trans hAr) hr v w hv hw]
end PositivityTheory.RgUd.Form.LeviSmoothness.stab
