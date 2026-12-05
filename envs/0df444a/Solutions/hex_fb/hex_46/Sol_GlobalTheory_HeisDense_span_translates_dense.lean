-- Prove2me | solution 1 for GlobalTheory.HeisDense.span_translates_dense
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:55:31.712468+00:00
-- url     : https://prove2.me/submissions/484d8709-5973-40ed-a9a8-2e863bab8082

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_73.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfOrthogonalTranslates
import Definitions.hex_5f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergTranslatesSpanDenseThetaFunctions
import Theorems.hex_7f.hex_8b.Thm_GlobalTheory_HeisDense_approx_uniform
import Theorems.hex_66.hex_a6.Thm_GlobalTheory_PlaceTensor_base_ne_zero
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_PlaceTensor_base_std
import Theorems.hex_db.hex_65.Thm_GlobalTheory_PlaceTensor_base_theta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisDense
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (f₀ : WO S T → ℂ) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsBase ψ θ S T sS sT ΛS ΛT f₀ → IsCovolOne (ratL T S) μ 𝓕 → ∀ f, IsThetaFunO ψ S T f → ∀ ε : ℝ, 0 < ε → ∃ f' ∈ Submodule.span ℂ (Set.range fun w : WO S T => heisO ψ S T w f₀), nrm2 μ 𝓕 (f - f') < ε := by
  intro D ψ θ S T sS sT ΛS ΛT f₀ μ 𝓕 hb hμ f hf ε hε
  obtain ⟨f', h1, h2⟩ := approx_uniform (base_std hb) (base_theta hb) (base_ne_zero hb) hf (Real.sqrt (ε / 2))
    (Real.sqrt_pos.2 (half_pos hε))
  refine ⟨f', h1, ?_⟩
  have h3 : μ 𝓕 = 1 := hμ.2.2
  have h4 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := 𝓕) (f := fun w => ‖(f - f') w‖ ^ 2) (C := ε / 2)
    (by rw [h3]; exact ENNReal.one_lt_top) fun x _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.sq_sqrt (half_pos hε).le]
      exact pow_le_pow_left₀ (norm_nonneg _) (h2 x) 2
  rw [Measure.real, h3, ENNReal.toReal_one, mul_one] at h4
  exact ((le_abs_self _).trans h4).trans_lt (half_lt_self hε)
