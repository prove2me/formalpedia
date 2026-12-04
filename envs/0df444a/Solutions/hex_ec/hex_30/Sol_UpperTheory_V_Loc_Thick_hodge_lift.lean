-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.hodge_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:12:40.924737+00:00
-- url     : https://prove2.me/submissions/30115832-fad9-48e0-83b3-2f697f138168

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_e4.hex_02.Thm_UpperTheory_V_Loc_Thick_mem_Ddr
import Theorems.hex_a8.hex_a7.Thm_UpperTheory_V_Loc_Thick_mem_FilD_iff
import Theorems.hex_41.hex_18.Thm_UpperTheory_V_Loc_Thick_smulD_mem
import Theorems.hex_a1.hex_2c.Thm_UpperTheory_V_Loc_Thick_FilD_succ_le
import Theorems.hex_ae.hex_d2.Thm_UpperTheory_V_Loc_Thick_strict
import Theorems.hex_8f.hex_ba.Thm_GlobalTheory_DRFil_Adapted_tensor
import Theorems.hex_e2.hex_31.Thm_GlobalTheory_DRFil_Spans_tensor
import Theorems.hex_95.hex_61.Thm_GlobalTheory_DRFil_TensInj_tensor
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_60.hex_80.Thm_GlobalTheory_MemLoc_TiedUnif_mem_FilD_iff
import Theorems.hex_10.hex_c3.Thm_UpperTheory_V_Loc_Thick_Red_comm
import Theorems.hex_08.hex_cf.Thm_UpperTheory_V_Loc_Thick_Red_pi
import Theorems.hex_56.hex_6e.Thm_UpperTheory_V_Loc_Thick_Red_tensor
import Theorems.hex_af.hex_42.Thm_UpperTheory_V_Loc_Thick_lift_param
import Theorems.hex_b6.hex_47.Thm_UpperTheory_V_Loc_Thick_rTensor_act
import Theorems.hex_c5.hex_ae.Thm_UpperTheory_V_Loc_Thick_rTensor_mem_range
import Theorems.hex_e6.hex_37.Thm_UpperTheory_V_Loc_Thick_rTensor_sm
import Theorems.hex_76.hex_76.Thm_UpperTheory_V_Loc_Thick_red_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
variable {E B V V' : Type} [Field E] [CommRing B] [Algebra ℚ_[l] E] [Algebra ℚ_[l] B] [Algebra E B]
  [IsScalarTower ℚ_[l] E B] [Module.Finite E B] {π : B →ₐ[E] E} (hπ : ∀ a, π a = 0 → IsNilpotent a)
  [AddCommGroup V] [Module B V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] B V] [FiniteDimensional ℚ_[l] V]
  [AddCommGroup V'] [Module E V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] E V'] [FiniteDimensional ℚ_[l] V']
  {p : V →ₗ[ℚ_[l]] V'} {Λ : (B →ₗ[E] E) → V →ₗ[ℚ_[l]] V'} (hV : Red π p Λ)
  {K : FinExt l} (ρ : Representation B ↥(GK K) V) (ρ' : Representation E ↥(GK K) V')
  (hρ : ∀ g x, p (ρ g x) = ρ' g (p x))
include hπ hV hρ
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution (hd : DeRham K ρ) {m : ℤ → ℕ} (h : HodgeType K ρ' m) : HodgeType K ρ m := by
  have hs : ∀ a, ∀ y ∈ FilD (GK K).subtype ρ' a, ∃ x ∈ FilD (GK K).subtype ρ a, p.rTensor (Bdr l) x = y := by
    intro a y hy
    obtain ⟨x, hx, e⟩ := strict K (resCoef ℚ_[l] ρ) (resCoef ℚ_[l] ρ') p hρ hV.surj hd a y
      ((mem_FilD_iff K ρ' a y).1 hy)
    exact ⟨x, (mem_FilD_iff K ρ a x).2 hx, e⟩
  intro i
  obtain ⟨x', hx', h⟩ := h i
  choose x hx e using fun a => hs i _ (hx' a)
  have hΛ : ∀ (f : B →ₗ[E] E) (J : Ideal B), (∀ j ∈ J, ∀ a, f (a * j) = π a * f j) →
      ∀ y ∈ (J • ⊤ : Submodule B (V ⊗[ℚ_[l]] Bdr l)), ∀ a, y ∈ FilD (GK K).subtype ρ a →
        (Λ f).rTensor (Bdr l) y ∈ FilD (GK K).subtype ρ' a := by
    intro f J hf y hy a hya
    refine ⟨(mem_Ddr _ _ _).2 fun g => ?_, rTensor_mem_range _ _ hya.2⟩
    rw [← (hV.tensor (Bdr l)).comm (actD (GK K).subtype ρ g) (actD (GK K).subtype ρ' g)
      (rTensor_act p _ _ (hρ g) _) hf hy, (mem_Ddr _ _ _).1 hya.1]
  refine ⟨x, hx, lift_param hπ (hV.tensor (Bdr l)) (((red_self ℚ_[l] π).tensor ↥K.1).pi (Fin (m i)))
    (par ↥K.1 x) (par ↥K.1 x') (fun c => ?_) _ _ _ _ (FilD_succ_le _ ρ i)
    (fun c => show ∑ a, smulD V K (c a) (x a) ∈ _ from Submodule.sum_mem _ fun a _ => smulD_mem K ρ _ i (hx a)) (hs (i + 1))
    (fun f J hf y hy => ⟨hΛ f J hf y hy i, hΛ f J hf y hy (i + 1)⟩) h⟩
  change p.rTensor _ (∑ a, sm V (Bdr l) (c a) (x a)) =
    ∑ a, sm V' (Bdr l) ((π.toLinearMap.restrictScalars ℚ_[l]).rTensor _ (c a)) (x' a)
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rTensor_sm (π.toLinearMap.restrictScalars ℚ_[l]) p hV.smul, e]
end UpperTheory.V.Loc.Thick
