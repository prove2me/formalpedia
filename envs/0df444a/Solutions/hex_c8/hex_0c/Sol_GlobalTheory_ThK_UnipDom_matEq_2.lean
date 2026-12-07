-- Prove2me | solution 2 for GlobalTheory.ThK.UnipDom.matEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:27:15.556605+00:00
-- url     : https://prove2.me/submissions/b4fe6b90-ebb2-42a6-8a03-f667875f3cbd

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinates
import Theorems.hex_dc.hex_22.Thm_GlobalTheory_ThK_UnipMat_unip_le
import Theorems.hex_df.hex_d4.Thm_GlobalTheory_ThK_UnipMat_Psi_cont
import Theorems.hex_47.hex_a7.Thm_GlobalTheory_ThK_UnipMat_mat_eq_Psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom
namespace GlobalTheory.ThK.UnipDom
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ →
    W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ Ψ : (Fin d₁ → AE F E) × AE F E → Matrix (Fin d) (Fin d) (AE F E),
      Continuous Ψ ∧ ∀ u ∈ unip σ W H', mat u = Ψ (coA σ W.J H' u, coC σ W.J H' u) := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' r s i₀ i₁ _ hW hA
  obtain rfl := hA.rank
  exact ⟨UnipMat.Psi σ W.J H', UnipMat.Psi_cont σ W.J H',
    fun u hu => UnipMat.mat_eq_Psi σ hW hA u (UnipMat.unip_le σ W H' hu)⟩
end GlobalTheory.ThK.UnipDom
