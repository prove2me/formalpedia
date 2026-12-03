-- Prove2me | Theorems.hex_0d.hex_01.Thm_P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_key__2cef06e30391
-- name    : P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_key__2cef06e30391
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T03:57:02.936388+00:00
-- url     : https://prove2.me/theorems/0d017deb-dbad-5044-ae42-b08137f6c171
-- title:
--   P2 M Positivity Theory Rg Ud Form Levi Smoothness stab key  2cef06e30391: P2 M Positivity Theory Rg Ud Form Levi Smoothness stab key  2cef06e30391
-- statement:
--   The P2 M Positivity Theory Rg Ud Form Levi Smoothness stab key  2cef06e30391 construction uses the P2 M Positivity Theory Rg Ud Form Levi Smoothness stab key  2cef06e30391 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/Stabilizers/Stab.lean#L58-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/Stabilizers/Stab.lean#L58-L93

import Definitions.hex_bf.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_ExistsBallPf
import Definitions.hex_0a.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_ConjCircleEqOne
import Definitions.hex_41.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_VmvMulVecApply
import Definitions.hex_d0.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_Stabilizers_Stab
import Theorems.hex_c9.hex_40.Thm_Formalism_MainNotions_Lnk_Mod_hAD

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

theorem P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_key__2cef06e30391 (hB : Lv ψ h π s B) (K : Subgroup (GL (Fin (m + 1)) k)) (D : Set (Fin (m + 1) → k))
    (hDK : ∀ η ∈ D, ∃ g ∈ K, nabs k (Matrix.GeneralLinearGroup.det g) = 1 ∧
      (∀ s : kˣ, pre g⁻¹ (ball (m + 1) s) = ball (m + 1) s) ∧
      ((g⁻¹ : GL (Fin (m + 1)) k) : Matrix (Fin (m + 1)) (Fin (m + 1)) k)ᵀ *ᵥ xi0 k m = xi0 k m + η)
    {A₀ A : AddSubgroup (Fin (m + 1) → k)} (hA₀ : IsLat A₀) (hA : IsLat A) (h0 : A₀ ≤ A) (hAD : (ann ψ A : Set _) ⊆ D)
    (r : kˣ) (hAr : A ≤ ball (m + 1) r) (hr : IsLat (ball (m + 1) r)) (v w : V) (hv : FixK (by omega) π K v)
    (hw : FixK (by omega) π K w) :
    ((A₀.relIndex A : ℕ) : ℂ) * B (avg ψ h π (xi0 k m) A v) w =
      ((A₀.relIndex (ball (m + 1) r) : ℕ) : ℂ) * B (avg ψ h π (xi0 k m) (ball (m + 1) r) v) w := by sorry

alias «PositivityTheory».«RgUd».«Form».«LeviSmoothness».«stab».«key'» := P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_key__2cef06e30391
