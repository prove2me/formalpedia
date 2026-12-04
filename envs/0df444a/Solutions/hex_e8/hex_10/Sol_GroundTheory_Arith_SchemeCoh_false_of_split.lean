-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.false_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:53:08.949561+00:00
-- url     : https://prove2.me/submissions/b58c86a6-1d5e-4e8a-9db6-22a9527b3d5b

import Mathlib
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Definitions.hex_c1.hex_57.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
import Theorems.hex_ac.hex_d2.Thm_GroundTheory_Arith_SchemeCoh_splitSection_spec
import Theorems.hex_b7.hex_13.Thm_GroundTheory_Arith_SchemeCoh_mem_towerLimit_splitSection
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul
import Theorems.hex_a8.hex_b8.Thm_GroundTheory_Arith_SchemeCoh_resF_fibreOne_ne_zero
import Theorems.hex_9f.hex_8e.Thm_P2M_GroundTheory_Arith_SchemeCoh_H__equiv__naturality_4575878c8334
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]
variable {W₁ W₂ : X.Opens} (hcov : W₁ ⊔ W₂ = ⊤)
  (hdisj : Disjoint ((W₁ ⊓ W₂ : X.Opens) : Set X) (closedFibre (A := A) X))
include hcov hdisj
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hΓ : Function.Surjective (algebraMap A Γ(X, ⊤)))
    (hsurj : ∀ x : (∀ n, Sheaf.H.{u} (modulesAb (fibreQuot A X n)) 0),
      x ∈ towerLimit (fibreTower A X) → x 0 ∈ LinearMap.range
      (H.linearMap.{u} A (quotPowπ (maximalIdeal A) (𝟙_ X.Modules) 0) 0))
    {x₁ x₂ : X} (hx₁ : x₁ ∈ closedFibre (A := A) X) (hx₁W : x₁ ∈ W₁)
    (hx₂ : x₂ ∈ closedFibre (A := A) X) (hx₂W : x₂ ∈ W₂) : False := by
  obtain ⟨h, hh⟩ := hsurj _ (mem_towerLimit_splitSection hcov hdisj)
  set g : Γ(X, ⊤) := Sheaf.H.equiv₀ (modulesAb (𝟙_ X.Modules)) isTerminalTop h
  obtain ⟨a, ha⟩ := hΓ g
  have hs : splitSection A hcov hdisj 0 = (algebraMap A Γ(X, ⊤) a) • fibreOne A X 0 := by
    have e1 : Sheaf.H.equiv₀ (modulesAb (fibreQuot A X 0)) isTerminalTop
        (H.linearMap A (quotPowπ (maximalIdeal A) (𝟙_ X.Modules) 0) 0 h) =
          splitSection A hcov hdisj 0 := by
      rw [hh]
      exact AddEquiv.apply_symm_apply _ _
    rw [← e1]
    change Sheaf.H.equiv₀ _ isTerminalTop (Sheaf.H.map.{u}
      (modulesAbMap (quotPowπ (maximalIdeal A) (𝟙_ X.Modules) 0)) 0 h) = _
    rw [← Sheaf.H.equiv₀_naturality]
    change (quotPowπ (maximalIdeal A) (𝟙_ X.Modules) 0).app ⊤ g = _
    have e2 : (show Γ(𝟙_ X.Modules, ⊤) from g) =
        algebraMap A Γ(X, ⊤) a • (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤))) := by
      rw [← ha]
      exact (mul_one (algebraMap A Γ(X, ⊤) a)).symm
    rw [e2]
    exact Scheme.Modules.Hom.app_smul _ _ _
  obtain ⟨hs₁, hs₂⟩ := splitSection_spec hcov hdisj 0
  rw [hs, resF_smul] at hs₁ hs₂
  rcases isUnit_or_isUnit_one_sub_self a with hu | hu
  · apply resF_fibreOne_ne_zero hx₂ hx₂W 0
    have hu' : IsUnit (resO (le_top : W₂ ≤ ⊤) (algebraMap A Γ(X, ⊤) a)) := (hu.map _).map _
    obtain ⟨v, hv⟩ := hu'
    rw [← hv] at hs₂
    have := congrArg (fun t => (↑v⁻¹ : Γ(X, W₂)) • t) hs₂
    simpa [smul_smul] using this
  · apply resF_fibreOne_ne_zero hx₁ hx₁W 0
    have hu' : IsUnit (resO (le_top : W₁ ≤ ⊤) (algebraMap A Γ(X, ⊤) (1 - a))) := (hu.map _).map _
    have e : resO (le_top : W₁ ≤ ⊤) (algebraMap A Γ(X, ⊤) (1 - a)) •
        resF (fibreQuot A X 0) (le_top : W₁ ≤ ⊤) (fibreOne A X 0) = 0 := by
      rw [map_sub, map_one, map_sub, map_one, sub_smul, one_smul, hs₁, sub_self]
    obtain ⟨v, hv⟩ := hu'
    rw [← hv] at e
    have := congrArg (fun t => (↑v⁻¹ : Γ(X, W₁)) • t) e
    simpa [smul_smul] using this
end GroundTheory.Arith.SchemeCoh
