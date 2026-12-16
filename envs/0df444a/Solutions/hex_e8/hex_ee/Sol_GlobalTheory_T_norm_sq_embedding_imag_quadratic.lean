-- Prove2me | solution 1 for GlobalTheory.T.norm_sq_embedding_imag_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T15:12:09.167125+00:00
-- url     : https://prove2.me/submissions/dcf04ccc-06e3-4ce0-b4de-0f6fc1f056d7

import Mathlib
import Definitions.hex_cf.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSqEmbeddingImagQuadratic
import Mathlib
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFMulPosPrincipal
import Definitions.hex_2e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSectionIntegralFiniteIdeleUpToUnits
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFFiniteIdeleUpToExtension
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSqEmbeddingImagQuadraticStatement
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] (d : ℕ) (δ : K) (io : K →+* ℂ), Module.finrank ℚ K = 2 → 0 < d → δ ^ 2 = -(d : K) →
    ∀ x : K, Complex.normSq (io x) = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  classical
  intro K _ _ d δ io hK hd hδ x
  let σ1 : K →ₐ[ℚ] ℂ := io.toRatAlgHom
  let σ2 : K →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp io).toRatAlgHom
  have hne : σ1 ≠ σ2 := by
    intro h
    have h1 : io δ = starRingEnd ℂ (io δ) := congrArg (fun σ : K →ₐ[ℚ] ℂ => σ δ) h
    have h2 : io δ ^ 2 = -(d:ℂ) := by rw [← map_pow, hδ]; simp
    have hre : (io δ).im = 0 := by
      have := congrArg Complex.im h1; simp at this; linarith
    have h3 : ((io δ) ^ 2).re = -(d:ℝ) := by rw [h2]; simp
    rw [sq, Complex.mul_re, hre] at h3
    have : (0:ℝ) < d := by exact_mod_cast hd
    nlinarith [sq_nonneg (io δ).re]
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = 2 := by
    rw [← hK]; convert AlgHom.card ℚ K ℂ
  have huniv : (Finset.univ : Finset (K →ₐ[ℚ] ℂ)) = {σ1, σ2} := by
    symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard, Finset.card_pair hne]
  have hn := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [huniv, Finset.prod_pair hne] at hn
  have e : σ1 x * σ2 x = io x * starRingEnd ℂ (io x) := rfl
  rw [e, Complex.mul_conj] at hn
  have hr : ((Algebra.norm ℚ x : ℚ) : ℝ) = Complex.normSq (io x) := by
    have := congrArg Complex.re hn
    simpa using this
  rw [hr, abs_of_nonneg (Complex.normSq_nonneg _)]
