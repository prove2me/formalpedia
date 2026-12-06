-- Prove2me | solution 1 for GlobalTheory.TypeStep.exists_typeDim_step
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:53:25.773757+00:00
-- url     : https://prove2.me/submissions/ca59b490-a2b3-4dcc-a4f7-63e35abe1c14

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIsCompactParahoricGLCompletionStatement
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInvStatement
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Definitions.hex_a2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTameStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
import Theorems.hex_5f.hex_32.Thm_GlobalTheory_HaarMat_exists_haar_intMat
import Theorems.hex_db.hex_ad.Thm_GlobalTheory_Mem_NrmCompl_exists_isNrm
import Theorems.hex_0f.hex_a1.Thm_GlobalTheory_SphCyclic_exists_isUnrM
import Theorems.hex_74.hex_aa.Thm_GlobalTheory_TypeStep_exists_haar_parJ
import Theorems.hex_f3.hex_5d.Thm_GlobalTheory_TypeStep_exists_typeVec
import Theorems.hex_3e.hex_4e.Thm_GlobalTheory_TypeStep_isOpen_GLint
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
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.TypeStep
theorem solution : ∀ (L : Type) [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L)), Deg1 P → ∀ (δ : (P.adicCompletion L)ˣ →* ℂˣ) (ν : ℕ → (P.adicCompletion L)ˣ →* ℂˣ), IsDel P δ → (∀ i, IsNu P (ν i)) → ∀ r t j : ℕ, 1 ≤ t → (∃ n, TypeDimAt P δ ν r t j n) ∧ ∃ z, StepAt P δ ν r t j z := by
  intro L _ _ P _ δ ν hδ hν r t j ht
  obtain ⟨nrm, hn⟩ := GlobalTheory.Mem.NrmCompl.exists_isNrm L P
  obtain ⟨V, i1, i2, ρ, hρ⟩ := GlobalTheory.SphCyclic.exists_isUnrM L P nrm hn ν hν r t j ht
  refine ⟨⟨_, nrm, hn, V, i1, i2, ρ, hρ, rfl⟩, ?_⟩
  letI : MeasurableSpace (P.adicCompletion L) := borel _
  obtain ⟨v₀, hv, hfix, -⟩ := hρ.sph
  obtain ⟨f, hf, U, hU, hJU, hfn⟩ := exists_typeVec P δ hδ nrm hn r (j * t) ρ v₀ hv hfix
  obtain ⟨μ, hμ, hμ1, hμK⟩ := exists_haar_parJ P r (j * t)
  obtain ⟨dx, hdx, -, hdx1⟩ := GlobalTheory.HaarMat.exists_haar_intMat L P (r + (j + 1) * t) (r + j * t)
  set K : Set (GL (Fin (r + j * t)) (P.adicCompletion L)) := ((GLint (OP P) (r + j * t) : Subgroup _) : Set (GL (Fin (r + j * t)) (P.adicCompletion L)))
  have hUm : MeasurableSet U := hU.measurableSet
  have hsub : parJ (OP P) (piP P : P.adicCompletion L) r (j * t) ⊆ K ∩ U := fun x hx => ⟨hx.1, hJU hx⟩
  have hc1 : 1 ≤ μ (K ∩ U) := hμ1 ▸ measure_mono hsub
  have hcT : μ (K ∩ U) < ⊤ := (measure_mono Set.inter_subset_left).trans_lt hμK
  set c : ℝ := μ.real (K ∩ U)
  have hcpos : 0 < c := ENNReal.toReal_pos (by positivity) hcT.ne
  have key : ∀ (g : GL (Fin (r + j * t)) (P.adicCompletion L) → V) (a : ℝ),
      (∀ k ∈ K, ‖g k‖ = a * U.indicator 1 k) → mcoef (OP P) μ g 1 = ((a ^ 2 * c : ℝ) : ℂ) := by
    intro g a hg
    unfold mcoef
    have e : ∀ k ∈ K, inner ℂ (g k) (g (k * 1)) =
        ((U.indicator (fun _ => a ^ 2) k : ℝ) : ℂ) := by
      intro k hk
      rw [mul_one, inner_self_eq_norm_sq_to_K, hg k hk]
      by_cases h : k ∈ U <;> simp [h]
    rw [setIntegral_congr_fun (isOpen_GLint P _).measurableSet e, integral_complex_ofReal,
      setIntegral_indicator hUm, setIntegral_const, smul_eq_mul, mul_comm]
  refine ⟨_, nrm, hn, V, i1, i2, ρ, hρ, ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • f, Submodule.smul_mem _ _ hf, μ, dx, hμ, hμ1, ?_,
    hdx, hdx1, rfl⟩
  rw [key _ (c ^ (-(1 / 2 : ℝ))) (fun k hk => ?_)]
  · have h2 : (c ^ (-(1 / 2 : ℝ))) ^ 2 = c⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcpos.le]
      norm_num
      exact Real.rpow_neg_one c
    rw [h2, inv_mul_cancel₀ hcpos.ne', Complex.ofReal_one]
  · rw [Pi.smul_apply, norm_smul, hfn k hk, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hcpos.le _)]
