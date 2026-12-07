-- Prove2me | solution 1 for PositivityTheory.ThKF.kill_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:12:31.921289+00:00
-- url     : https://prove2.me/submissions/0a521715-c92c-442b-b1d4-7830bb4e9305

import Definitions.hex_2c.hex_6a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Factor
import Definitions.hex_6b.hex_97.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsEnlarge
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_f7.hex_2c.Thm_GlobalTheory_PureFactor_exists_rest_factor
import Theorems.hex_ed.hex_67.Thm_GlobalTheory_PureFactor_update_eventually
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_TensUniq_pure_mem_schA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace PositivityTheory.ThKF
theorem _root_.solution (hI : ILeft) {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
    (hp : IsPair B M χX χW om r s r' s') (J : Fn F n d →ₗ[ℂ] (UA σ W.J → ℂ)) (hJ : ∀ Φ ∈ schA F _, J Φ = M.I om Φ)
    (v : Pl F) (f : SInf F (Fin n × Fin d)) (φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) (h1 : ∀ v, φ v ∈ SB _) (h2 : Std φ)
    (z : (Fin n × Fin d → Fv F v) → ℂ) (hz : z ∈ augAt om v) : J (pure f (Function.update φ v z)) = 0 := by
  obtain ⟨ρ, hρ, hρ'⟩ := GlobalTheory.PureFactor.exists_rest_factor v f φ h2
  let t : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] Fn F n d :=
    { toFun := fun z => tens (evFin F v) z ρ
      map_add' := fun x y => funext fun _ => add_mul _ _ _
      map_smul' := fun a x => funext fun _ => mul_assoc _ _ _ }
  have mem : ∀ y ∈ SB _, t y ∈ schA F _ := fun y hy => by
    change tens (evFin F v) y ρ ∈ _
    rw [hρ']
    refine GlobalTheory.TensUniq.pure_mem_schA f _ (fun u => ?_) (GlobalTheory.PureFactor.update_eventually φ v y h2)
    by_cases hu : u = v
    · subst hu; rw [Function.update_self]; exact hy
    · rw [Function.update_of_ne hu]; exact h1 u
  rw [← hρ']
  change (J ∘ₗ t) z = 0
  refine (Submodule.span_le.2 ?_ : augAt om v ≤ LinearMap.ker (J ∘ₗ t)) hz
  rintro _ ⟨g, -, y, hy, y₁, hy₁, ha, rfl⟩
  have e : om (g, 1) (t y) = t y₁ := ha ρ ⟨hρ, mem y hy⟩
  change J (t (y₁ - y)) = 0
  rw [map_sub, map_sub, hJ _ (mem y₁ hy₁), hJ _ (mem y hy), ← e, hI F E σ B n d X W M χX χW om r s r' s' hp _ (mem y hy), sub_self]
end PositivityTheory.ThKF
