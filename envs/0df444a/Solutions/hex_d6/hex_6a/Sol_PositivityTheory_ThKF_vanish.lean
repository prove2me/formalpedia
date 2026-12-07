-- Prove2me | solution 1 for PositivityTheory.ThKF.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:33.578893+00:00
-- url     : https://prove2.me/submissions/aa18bfad-3c7f-454f-b63b-9a0256fa2ca7

import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_2c.hex_6a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Factor
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_85.hex_1c.Thm_PositivityTheory_ThKF_desc
import Theorems.hex_5e.hex_41.Thm_PositivityTheory_ThKF_exists_pureML
import Theorems.hex_4a.hex_d4.Thm_PositivityTheory_ThKF_ext_of
import Theorems.hex_f4.hex_82.Thm_PositivityTheory_ThKF_ext_off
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
theorem _root_.solution {κ : Type} [Fintype κ] {Z P : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup P] [Module ℂ P]
    {Q : Pl F → Type} [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] (J : ((κ → AF F) → ℂ) →ₗ[ℂ] Z)
    {w : ∀ v : Pl F, (κ → Fv F v) → ℂ} (hw : Std w) (T : Finset (Pl F)) (p : SInf F κ →ₗ[ℂ] P)
    (q : ∀ v, ((κ → Fv F v) → ℂ) →ₗ[ℂ] Q v) (S₀ : Submodule ℂ (SInf F κ)) (S : ∀ v : Pl F, Submodule ℂ ((κ → Fv F v) → ℂ))
    (hS : ∀ v ∉ T, w v ∈ S v)
    (h : ∀ f ∈ S₀, ∀ φ, (∀ v, φ v ∈ S v) → (∀ v ∉ T, φ v = w v) → (p f = 0 ∨ ∃ v, q v (φ v) = 0) → J (pure f φ) = 0)
    {m : ℕ} (f : Fin m → SInf F κ) (φ : Fin m → ∀ v : Pl F, (κ → Fv F v) → ℂ) (hf : ∀ i, f i ∈ S₀)
    (hφ : ∀ i v, φ i v ∈ S v) (hoff : ∀ i, ∀ v ∉ T, φ i v = w v)
    (h0 : ∑ i, p (f i) ⊗ₜ[ℂ] (PiTensorProduct.tprod ℂ fun v : T => q v (φ i v)) = 0) : J (∑ i, pure (f i) (φ i)) = 0 := by
  obtain ⟨l, hl⟩ := exists_pureML hw T
  obtain ⟨L, hL⟩ := desc (Q := fun v : T => Q v) ((LinearMap.compMultilinearMapₗ ℂ J) ∘ₗ l) p (fun v : T => q v) S₀ (fun v => S v)
    (fun f hf ψ hψ hz => by
      change J (l f ψ) = 0
      rw [hl]
      refine h f hf _ (fun v => ?_) (ext_off w T ψ) (hz.imp_right fun ⟨v, hv⟩ => ⟨v, ?_⟩)
      · unfold ext; split_ifs with hv
        exacts [hψ ⟨v, hv⟩, hS v hv]
      · unfold ext; rw [dif_pos v.2]; exact hv)
  have := congrArg L h0
  rw [map_sum, map_zero] at this
  rw [map_sum, ← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hL (f i) (hf i) (fun v => φ i v) fun v => hφ i v]
  change _ = J (l (f i) _)
  rw [hl, ext_of (hoff i)]
end PositivityTheory.ThKF
