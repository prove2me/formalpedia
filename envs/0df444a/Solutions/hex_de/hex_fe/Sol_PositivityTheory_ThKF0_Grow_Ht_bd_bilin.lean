-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Ht.bd_bilin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:53:56.036464+00:00
-- url     : https://prove2.me/submissions/15460c21-b0e9-4376-939d-56f40d07e015

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Theorems.hex_01.hex_6a.Thm_PositivityTheory_ThKF0_Grow_Ht_Sz_mul
import Theorems.hex_d8.hex_ed.Thm_PositivityTheory_ThKF0_Grow_Ht_Sz_sum
import Theorems.hex_cf.hex_e9.Thm_PositivityTheory_ThKF0_Grow_Ht_exists_sz
import Theorems.hex_25.hex_1e.Thm_PositivityTheory_ThKF0_Grow_Ht_bd_of_sz
import Theorems.hex_d5.hex_1c.Thm_PositivityTheory_ThKF0_Grow_Ht_bilin
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKF0.Grow.Ht
theorem _root_.solution {A ι : Type} [CommRing A] [Algebra (AF F) A] [Fintype ι] (β : Module.Basis ι (AF F) A) {n d : ℕ}
    (e : Matrix (Fin n) (Fin d) A ≃ₗ[AF F] Pt F κ) : ∃ (m₀ : ℕ) (K : ℝ), 1 ≤ m₀ ∧ 0 ≤ K ∧
      ∀ (M : Matrix (Fin n) (Fin n) A) (N : Matrix (Fin d) (Fin d) A) (s : Pt F κ →ₗ[AF F] Pt F κ) (a b : ℕ) (x y : ℝ),
        0 ≤ x → 0 ≤ y → (∀ w, s w = e (M * e.symm w * Nᵀ)) → (∀ i j k, Sz a x (β.repr (M i j) k)) →
        (∀ i j k, Sz b y (β.repr (N i j) k)) → Bd s (a * b * m₀) (K * (x * y)) := by
  let l : κ ⊕ κ → Matrix (Fin n) (Fin d) A →ₗ[AF F] AF F := fun i =>
    LinearMap.proj i ∘ₗ (crd F κ).toLinearMap ∘ₗ e.toLinearMap
  let u : κ ⊕ κ → Matrix (Fin n) (Fin d) A := fun j => e.symm ((crd F κ).symm (Pi.single j 1))
  obtain ⟨m₀, c₀, hm₀, hc₀, h₀⟩ := exists_sz (F := F)
    fun q : ((κ ⊕ κ) × (κ ⊕ κ)) × ((Fin n × Fin n × ι) × (Fin d × Fin d × ι)) =>
      l q.1.1 (Matrix.single q.2.1.1 q.2.1.2.1 (β q.2.1.2.2) * u q.1.2 *
        (Matrix.single q.2.2.1 q.2.2.2.1 (β q.2.2.2.2))ᵀ)
  refine ⟨m₀, Fintype.card (κ ⊕ κ) * (Fintype.card ((Fin n × Fin n × ι) × (Fin d × Fin d × ι)) * c₀), hm₀,
    by positivity, fun M N s a b x y hx hy hs hA hB => ?_⟩
  have hbd : Bd s (a * b * m₀) _ := bd_of_sz (c := Fintype.card ((Fin n × Fin n × ι) × (Fin d × Fin d × ι)) *
      (x * y * c₀)) (by positivity) fun i j => by
    have e' : crd F κ (s ((crd F κ).symm (Pi.single j 1))) i = l i (M * u j * Nᵀ) := by rw [hs]; rfl
    rw [e', bilin β (l i) (u j) M N]
    exact Sz.sum fun p => ((hA _ _ _).mul (hB _ _ _)).mul (h₀ ((i, j), p))
  convert hbd using 1
  ring
end PositivityTheory.ThKF0.Grow.Ht
