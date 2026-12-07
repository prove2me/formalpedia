-- Prove2me | solution 1 for PositivityTheory.ThKF.A.exists_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:47.10146+00:00
-- url     : https://prove2.me/submissions/7d4e1ed0-75ab-43df-b0a0-8a8348d01ae8

import Mathlib
import Definitions.hex_cc.hex_ec.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanUnitIdempotentSmulMixedSpaceVecPairAs
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_25.hex_b2.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_EqOfInner
import Definitions.hex_48.hex_c0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsCharNe
import Theorems.hex_d3.hex_ee.Thm_PositivityTheory_ThKF_A_exists_sb_one
import Theorems.hex_20.hex_d1.Thm_PositivityTheory_ThKF_A_pureA_mem
import Theorems.hex_2d.hex_f9.Thm_PositivityTheory_ThKF_A_apply_pure
import Theorems.hex_c7.hex_cd.Thm_PositivityTheory_ThKF_A_pureA_inj
import Theorems.hex_80.hex_46.Thm_PositivityTheory_ThKF_W_exists_schwartz_slice
import Theorems.hex_74.hex_96.Thm_PositivityTheory_ThKF_W_pureA_add
import Theorems.hex_24.hex_9d.Thm_PositivityTheory_ThKF_W_pureA_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.A
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThKF.W GlobalTheory.HeisSchA
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF.A
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (S : Module.End ℂ ((κ → AF F) → ℂ))
    (hp : ∀ Φ ∈ schA F κ, S Φ ∈ schA F κ)
    (hS : ∀ m, ∀ Φ ∈ schA F κ, S (schr ψ (finE2 F m) Φ) = schr ψ (finE2 F m) (S Φ)) :
    ∃ T : SInf F κ →ₗ[ℂ] SInf F κ, ∀ f : SInf F κ, ∀ g ∈ SB (κ → Af F), S (pureA F f g) = pureA F (T f) g := by
  obtain ⟨g₀, h₀, h₁⟩ := exists_sb_one (F := F) (κ := κ)
  choose T hT using fun f : SInf F κ => exists_schwartz_slice _ (hp _ (pureA_mem f h₀)) 0
  have h : ∀ f : SInf F κ, ∀ g ∈ SB (κ → Af F), S (pureA F f g) = pureA F (T f) g := fun f g hg => by
    rw [apply_pure hψ S hS f h₀ h₁ hg, show ⇑(T f) = _ from funext (hT f)]
  refine ⟨⟨⟨T, fun a b => DFunLike.coe_injective (pureA_inj h₁ ?_)⟩, fun c a => DFunLike.coe_injective (pureA_inj h₁ ?_)⟩, h⟩
  · rw [← h _ _ h₀, show ⇑(a + b) = ⇑a + ⇑b from rfl, pureA_add, map_add, h _ _ h₀, h _ _ h₀, ← pureA_add]
    rfl
  · rw [← h _ _ h₀, show ⇑(c • a) = c • ⇑a from rfl, pureA_smul, map_smul, h _ _ h₀, ← pureA_smul]
    rfl
end PositivityTheory.ThKF.A
