-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_mem_mcPts_update_bfb447af2f14
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:30:52.629421+00:00
-- url     : https://prove2.me/submissions/d757b0cb-bbe3-41c3-9636-94922e565666

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem
import Theorems.hex_44.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_segrePoly_update_1dcd3b7e47c8
import Theorems.hex_49.hex_19.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_aeval_C_mk_rename_2444ff7d9b8e
import Theorems.hex_58.hex_05.Thm_ReciprocityTheory_AnForm_R_aeval_smul_of_isMultiHomog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsChartDenNotMem
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.PtsChartDenNotMem
theorem _root_.solution (P : Ideal (MRing ι)) (hP : IsMultiHomogIdeal P)
    (J : Ideal (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ))
    (hJP : ∀ f ∈ P, rename PtsSegreChart.coordEquiv (map (Int.castRingHom ℂ) f) ∈ J)
    (w : ((k : K) → ι k) → ℂ) (hw : ∀ f ∈ RingHom.ker (segreConeMap J), eval w f = 0)
    (a : (k : K) → ι k) (ha : w a ≠ 0) :
    (fun q : Σ k, ι k => w (Function.update a q.1 q.2)) ∈ mcPts P := by
  refine ⟨fun k => ⟨a k, by simpa using ha⟩, ?_⟩
  let Φ : MRing ι →+* MvPolynomial ((k : K) → ι k) ℂ :=
    (rename fun q : Σ k, ι k => Function.update a q.1 q.2).toRingHom.comp (map (Int.castRingHom ℂ))
  have hle : P ≤ (RingHom.ker (segreConeMap J)).comap Φ := by
    obtain ⟨S, hS, hPS⟩ := hP
    rw [hPS, Ideal.span_le]
    intro g hg
    obtain ⟨b, hb⟩ := hS g hg
    have hgh : ReciprocityTheory.AnForm.R.IsMultiHomog (map (Int.castRingHom ℂ) g) b :=
      fun m hm k => hb m (MvPolynomial.support_map_subset _ _ hm) k
    have hgJ : rename PtsSegreChart.coordEquiv (map (Int.castRingHom ℂ) g) ∈ J :=
      hJP g (by rw [hPS]; exact Ideal.subset_span hg)
    show segreConeMap J (rename _ (map (Int.castRingHom ℂ) g)) = 0
    rw [segreConeMap, aeval_rename]
    have hpt : ((fun a => (X () * C (Ideal.Quotient.mk J (PtsSegreChart.segrePoly a)) :
        MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J))) ∘
        fun q : Σ k, ι k => Function.update a q.1 q.2) =
        fun q => (X () * C (Ideal.Quotient.mk J (∏ k' ∈ Finset.univ.erase q.1,
          (X (PtsSegreChart.coordEquiv ⟨k', a k'⟩) : MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ)))) *
          C (Ideal.Quotient.mk J (X (PtsSegreChart.coordEquiv q))) := by
      funext q
      simp only [Function.comp_apply, segrePoly_update, map_mul, Sigma.eta]
      ring
    have hs := ReciprocityTheory.AnForm.R.aeval_smul_of_isMultiHomog hgh
      (fun k => (X () * C (Ideal.Quotient.mk J (∏ k' ∈ Finset.univ.erase k,
        (X (PtsSegreChart.coordEquiv ⟨k', a k'⟩) : MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ))) :
          MvPolynomial Unit (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J)))
      (fun q => C (Ideal.Quotient.mk J (X (PtsSegreChart.coordEquiv q))))
    beta_reduce at hs
    rw [hpt, hs, aeval_C_mk_rename,
      Ideal.Quotient.eq_zero_iff_mem.2 hgJ, map_zero, mul_zero]
  intro f hf
  have := hw _ (hle hf)
  simpa [Φ, eval_rename, Function.comp_def] using this
end GroundTheory.Heights₂.Heights.PtsChartDenNotMem
