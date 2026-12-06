-- Prove2me | solution 1 for GlobalTheory.SkewDetParity.det_eq_unit_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:48:06.236529+00:00
-- url     : https://prove2.me/submissions/d2f67b80-acda-4be6-a667-72d598470060

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_56.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ComplementaryThetaInert_f980e4d7288fd492
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_02.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrimeStatement
import Definitions.hex_56.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlaceStatement
import Definitions.hex_2a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentMaxValuationStatement
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisAtPrimeOfIsLatticeStatement
import Definitions.hex_23.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerDenominatorNotMemOfValuationLeOneStatement
import Definitions.hex_7f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorConjLocalCoordsLatticeStatement
import Definitions.hex_7f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeInverseGramLocalBasisIntegralStatement
import Definitions.hex_75.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDetEqUnitMulNormAtInert
import Theorems.hex_44.hex_eb.Thm_GlobalTheory_HermLineZeros_exists_of_fixed
import Theorems.hex_a1.hex_34.Thm_GlobalTheory_SkewDetParity_parity_at
import Theorems.hex_54.hex_87.Thm_GlobalTheory_SkewDetParity_sigma_sigma
import Theorems.hex_3b.hex_bc.Thm_GlobalTheory_SkewDetParity_val_algebraMap
import Theorems.hex_65.hex_23.Thm_GlobalTheory_SkewDetParity_val_sigma
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SkewDetParity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (n r s : ℕ) (W : Spc F E n), W.IsSkew σ B r s → Even n →
    ∀ (v : Pl F) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w → IsField (Fv F v ⊗[F] E) →
    ∃ (y : Fv F v ⊗[F] E) (u : Fv F v), Valued.v u = 1 ∧
      (1 : Fv F v) ⊗ₜ[F] W.J.det = algebraMap (Fv F v) (Fv F v ⊗[F] E) u *
        (y * Algebra.TensorProduct.map (AlgHom.id (Fv F v) (Fv F v)) σ y) := by
  intro F E _ _ _ _ _ σ B hB n r s W hW hn v w hin _
  by_cases hJ : W.J.det = 0
  · exact ⟨0, 1, map_one _, by simp [hJ]⟩
  obtain ⟨a, ha0, hva⟩ := parity_at σ v w hin n W.J W.L hW.lat hW.dual hn hJ
  have hmap : W.J.map σ = -W.Jᵀ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.transpose_apply]
    rw [← hW.skew j i]
  have hfix : σ W.J.det = W.J.det := by
    rw [AlgHom.map_det]
    change (W.J.map σ).det = _
    rw [hmap, Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin, hn.neg_one_pow, one_mul]
  obtain ⟨c, hc⟩ := GlobalTheory.HermLineZeros.exists_of_fixed hB.cm _ hfix
  have hfixN : σ (a * σ a) = a * σ a := by
    rw [map_mul, sigma_sigma σ hB.cm, mul_comm]
  obtain ⟨β, hβ⟩ := GlobalTheory.HermLineZeros.exists_of_fixed hB.cm _ hfixN
  have hσa0 : σ a ≠ 0 := by
    intro h0; apply ha0; exact (map_eq_zero_iff σ σ.toRingHom.injective).1 h0
  have hβ0 : β ≠ 0 := by
    intro h0; rw [h0, map_zero] at hβ; exact mul_ne_zero ha0 hσa0 hβ.symm
  refine ⟨(1 : Fv F v) ⊗ₜ[F] a, algebraMap F (Fv F v) (c / β), ?_, ?_⟩
  · rw [show Valued.v (algebraMap F (Fv F v) (c / β)) = v.valuation F (c / β) from
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (c / β), ← val_algebraMap v w hin, map_div₀, map_div₀, hc, hβ,
      map_mul, val_sigma σ v w hin, hva, sq]
    have : w.valuation E a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
    exact div_self (mul_ne_zero this this)
  · have key : (algebraMap F (Fv F v) (c / β)) ⊗ₜ[F] (algebraMap F E β) = (1 : Fv F v) ⊗ₜ[F] W.J.det := by
      rw [Algebra.algebraMap_eq_smul_one (c / β), TensorProduct.smul_tmul, Algebra.smul_def, ← map_mul,
        div_mul_cancel₀ _ hβ0, hc]
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hβ,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← key]
    simp
