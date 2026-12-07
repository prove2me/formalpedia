-- Prove2me | solution 1 for GlobalTheory.OrthHeisPhase.transpose_mulVec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:07.458601+00:00
-- url     : https://prove2.me/submissions/877ddd4a-7e68-43b9-935e-3f37a8e49c24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalHeisenbergOperatorsLaw
import Definitions.hex_dc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoublingSchrodingerFormula
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.OrthHeisPhase
namespace GlobalTheory.OrthHeisPhase
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {d d₁ : ℕ}
    (J : Matrix (Fin d) (Fin d) E) (ι : Matrix (Fin d) (Fin d₁) E) (x : Fin d → E)
    (h : ∀ u, form σ J (ι *ᵥ u) x = 0) : ιᵀ *ᵥ (J *ᵥ fun k => σ (x k)) = 0 := by
  funext m
  have := h (Pi.single m 1)
  rw [Matrix.mulVec_single_one] at this
  exact this
end GlobalTheory.OrthHeisPhase
