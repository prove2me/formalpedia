-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.GReal.realWhitAll_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:54:42.722727+00:00
-- url     : https://prove2.me/submissions/86d97695-d347-4f6d-93e4-be394824b8fa

import Definitions.hex_ba.hex_a4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_GramPreimageBox
import Definitions.hex_e5.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsSchwartzPolyGauss
import Definitions.hex_57.hex_f9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsBumpFourier
import Definitions.hex_46.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_EqOfBox
import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_ac.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_CpowProdOfReal
import Theorems.hex_6a.hex_09.Thm_PositivityTheory_SiegelWeilFormula_GReal_borel_herm
import Theorems.hex_5b.hex_4c.Thm_PositivityTheory_SiegelWeilFormula_GReal_borel_tens
import Theorems.hex_4a.hex_62.Thm_PositivityTheory_SiegelWeilFormula_GReal_dens_box
import Theorems.hex_11.hex_f0.Thm_PositivityTheory_SiegelWeilFormula_GReal_det_herm_ygAll
import Theorems.hex_19.hex_5e.Thm_PositivityTheory_SiegelWeilFormula_GReal_eq_of_box
import Theorems.hex_83.hex_88.Thm_PositivityTheory_SiegelWeilFormula_GReal_exists_crdHomeo
import Theorems.hex_16.hex_23.Thm_PositivityTheory_SiegelWeilFormula_GReal_exists_map_eq_smul
import Theorems.hex_81.hex_c9.Thm_PositivityTheory_SiegelWeilFormula_GReal_exists_schwartz_polyGauss
import Theorems.hex_1a.hex_9c.Thm_PositivityTheory_SiegelWeilFormula_GReal_exists_ybHomeo
import Theorems.hex_6d.hex_fb.Thm_PositivityTheory_SiegelWeilFormula_GReal_exists_ygHomeo
import Theorems.hex_c2.hex_42.Thm_PositivityTheory_SiegelWeilFormula_GReal_haar_volE
import Theorems.hex_7a.hex_31.Thm_PositivityTheory_SiegelWeilFormula_GReal_haar_volW
import Theorems.hex_35.hex_af.Thm_PositivityTheory_SiegelWeilFormula_GReal_integral_whI
import Theorems.hex_2b.hex_bf.Thm_PositivityTheory_SiegelWeilFormula_GReal_isOpen_unitDet
import Theorems.hex_89.hex_fd.Thm_PositivityTheory_SiegelWeilFormula_GReal_isSchwartzInf_comp
import Theorems.hex_58.hex_15.Thm_PositivityTheory_SiegelWeilFormula_GReal_pairHerm_comm
import Theorems.hex_66.hex_e8.Thm_PositivityTheory_SiegelWeilFormula_GReal_psi_pairHerm
import Theorems.hex_78.hex_43.Thm_PositivityTheory_SiegelWeilFormula_GReal_secondCountable_tens
import Theorems.hex_8e.hex_c4.Thm_PositivityTheory_SiegelWeilFormula_GReal_selfDual_const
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
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (hWR : WR.WRSt) : RealWhitAll := by
  intro F E _ _ _ _ _ σ hCM M J hJ n ψ hψ ι _ θ l hP ε fr hfr g P μ ν hμ hν
  classical
  haveI : IsTotallyReal F := hCM.1
  haveI := secondCountable_tens (F := F) (E := E)
  haveI := borel_tens (F := F) (E := E)
  haveI := borel_herm (F := F) (E := E) σ n
  obtain ⟨eC, heC⟩ := exists_crdHomeo σ hCM ψ θ l hP fr g
  obtain ⟨eb, heb⟩ := exists_ybHomeo σ hCM ψ θ l hP g
  obtain ⟨eg, heg⟩ := exists_ygHomeo σ hCM ψ θ l hP g
  haveI := haar_volE ι n
  haveI := haar_volW ι M n
  haveI : μ.IsAddHaarMeasure := hμ.1
  haveI : ν.IsAddHaarMeasure := hν.1
  obtain ⟨cμ, hcμ0, hcμ⟩ := exists_map_eq_smul (volume : Measure (ι → Fin M → Fin n → ℂ)) μ eC
  obtain ⟨cb, hcb0, hcb⟩ := exists_map_eq_smul (volume : Measure (ι → WR.E n)) ν eb
  obtain ⟨cg, hcg0, hcg⟩ := exists_map_eq_smul (volume : Measure (ι → WR.E n)) ν eg
  have hl : ∀ i, l i ≠ 0 := hP.ne
  have hnorm : ((cb : ℝ) * cg) = ∏ i, |l i| ^ (n ^ 2) := by
    refine selfDual_const l hl ν (fun S T => psiInf F ψ (pairHerm (Ainf F) σ n S T)) hν eb.toHomeomorph
      eg.toHomeomorph (map_zero eb) (fun S T => ?_) (fun S T => by rw [pairHerm_comm]) cb cg hcb hcg
    have := psi_pairHerm σ hCM ψ θ l hP g S T
    rw [← heb, ← heg] at this
    exact this
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_schwartz_polyGauss (fun i => 2 * Real.pi * |l i|)
      (fun i => by have := abs_pos.2 (hl i); positivity) P
    have : phiInf θ l fr g P = fun X => f (eC X) := by
      funext X; rw [hf, heC]; rfl
    rw [this]; exact isSchwartzInf_comp eC f
  intro gi hgi T hT

  have hw : ∀ i, ∃ gg : WR.E n → ℂ, ContinuousOn gg {y | (herm y).det ≠ 0} ∧
      (∀ S : Set (WR.E n), IsCompact S → S ⊆ {y | (herm y).det ≠ 0} →
        ∫ x in gramX (ε i) ⁻¹' (herm '' S), evX (P i) x * gs (2 * Real.pi * |l i|) x = ∫ y in S, gg y) ∧
      ∀ β : WR.E n, (herm β).det ≠ 0 → ∃ W : ℂ → ℂ, Differentiable ℂ W ∧
        (∃ σ₀ : ℝ, ∀ z : ℂ, σ₀ < z.re →
          Integrable (fun y => ((WR.dP y : ℝ) : ℂ) ^ (-z) * secN (ε i) (2 * Real.pi * |l i|) (2 * Real.pi * l i) (P i) (herm y) *
            WR.chr (2 * Real.pi * l i) β y) ∧
          W z = ∫ y, ((WR.dP y : ℝ) : ℂ) ^ (-z) * secN (ε i) (2 * Real.pi * |l i|) (2 * Real.pi * l i) (P i) (herm y) *
            WR.chr (2 * Real.pi * l i) β y) ∧
        W 0 = ((2 * Real.pi / |2 * Real.pi * l i|) ^ (n ^ 2) : ℝ) * gg β := by
    intro i
    have hc : 0 < 2 * Real.pi * |l i| := by have := abs_pos.2 (hl i); positivity
    refine hWR M n (ε i) (2 * Real.pi * |l i|) (2 * Real.pi * l i) hc ?_ (P i)
    rcases le_or_gt 0 (l i) with h | h
    · left; rw [abs_of_nonneg h]
    · right; rw [abs_of_neg h]; ring
  choose gg hggc hggd hggW using hw
  have hβ : ∀ i, (herm (ygAll σ θ g T i)).det ≠ 0 := det_herm_ygAll σ hCM ψ θ l hP g T hT
  choose Wi hWid hWrest using fun i => hggW i (ygAll σ θ g T i) (hβ i)
  choose σ₀ hσ₀ using fun i => (hWrest i).1
  have hWi0 := fun i => (hWrest i).2
  set s0 : ℂ := ((M : ℂ) - n) / 2 with hs0
  set c : ℂ := (cb : ℂ) * (cμ : ℂ) * ∏ i, (((|l i|⁻¹) ^ (n ^ 2) : ℝ) : ℂ) with hcdef
  have hcc : (cg : ℂ) * c = cμ := by
    have h1 : ((cb : ℝ) * cg) * ∏ i, (|l i|⁻¹) ^ (n ^ 2) = 1 := by
      rw [hnorm, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [← mul_pow, mul_inv_cancel₀ (abs_pos.2 (hl i)).ne', one_pow]
    have h2 : ((((cb : ℝ) * cg) * ∏ i, (|l i|⁻¹) ^ (n ^ 2) : ℝ) : ℂ) = 1 := by rw [h1]; simp
    rw [hcdef]
    push_cast at h2 ⊢
    linear_combination (cμ : ℂ) * h2
  have hB : IsOpen {S : HermR (Ainf F) σ n | IsUnit (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det} :=
    isOpen_unitDet σ ψ θ l hP n
  haveI : T2Space (HermR (Ainf F) σ n) := eg.toHomeomorph.symm.t2Space
  have hGd : ContinuousOn (fun S : HermR (Ainf F) σ n => c * ∏ i, gg i (eg S i))
      {S : HermR (Ainf F) σ n | IsUnit (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det} := by
    refine continuousOn_const.mul (continuousOn_finset_prod _ fun i _ => ?_)
    refine (hggc i).comp ((continuous_apply i).comp eg.continuous).continuousOn fun S hS => ?_
    show (herm (eg S i)).det ≠ 0
    rw [heg]; exact det_herm_ygAll σ hCM ψ θ l hP g S hS i
  have hval : gi T = c * ∏ i, gg i (eg T i) := by
    refine eq_of_box ν _ hB gi _ hgi.1 hGd T hT fun U hU => ?_
    have hU' : eg '' (U ∩ {S | IsUnit (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det}) ∈ nhds (eg T) :=
      eg.toHomeomorph.isOpenMap.image_mem_nhds (Filter.inter_mem hU (hB.mem_nhds hT))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU'
    have hr2 : 0 < r / 2 := by positivity
    set K : ι → Set (WR.E n) := fun i => Metric.closedBall (eg T i) (r / 2) with hK
    have hpi : Set.univ.pi K = Metric.closedBall (eg T) (r / 2) := (closedBall_pi _ hr2.le).symm
    have hsub : ∀ x, eg x ∈ Set.univ.pi K → x ∈ U ∧ IsUnit (x : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det := by
      intro x hx
      rw [hpi] at hx
      obtain ⟨y, hy, hxy⟩ := hball (Metric.closedBall_subset_ball (by linarith) hx)
      rw [← eg.injective hxy]; exact hy
    have hKd : ∀ i, K i ⊆ {y | (herm y).det ≠ 0} := by
      intro i y hy
      have hz : eg (eg.symm (Function.update (eg T) i y)) ∈ Set.univ.pi K := by
        rw [ContinuousAddEquiv.apply_symm_apply]
        intro j _
        rcases eq_or_ne j i with rfl | hj
        · simpa using hy
        · simp only [Function.update_of_ne hj, hK]; exact Metric.mem_closedBall_self hr2.le
      have h2 := det_herm_ygAll σ hCM ψ θ l hP g _ (hsub _ hz).2 i
      rw [← heg, ContinuousAddEquiv.apply_symm_apply] at h2
      simpa using h2
    have hKc : ∀ i, IsCompact (K i) := fun i => isCompact_closedBall _ _
    have hSc : IsCompact (eg ⁻¹' Set.univ.pi K) := by
      rw [hpi]; exact eg.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
    have hSB : eg ⁻¹' Set.univ.pi K ⊆
        {S : HermR (Ainf F) σ n | IsUnit (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det} :=
      fun x hx => (hsub x hx).2
    refine ⟨eg ⁻¹' Set.univ.pi K, hSc, fun x hx => (hsub x hx).1, hSB, ?_, ?_⟩
    · rw [hpi]
      exact eg.continuous.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr2)
    · rw [← hgi.2 _ hSc hSB]
      exact dens_box σ hCM ψ θ l hP J hJ ε fr hfr g P μ eC heC cμ hcμ ν eg heg cg hcg gg hggd K hKc hKd c hcc
  refine ⟨fun z => (cb : ℂ) * (cμ : ℂ) * ∏ i, Wi i (z - s0), ?_, ?_, ((M : ℝ) - n) / 2 + ∑ i, |σ₀ i|,
    fun z hz => ?_⟩
  · refine (differentiable_const _).mul ?_
    have := Differentiable.finset_prod (u := Finset.univ) (f := fun i z => Wi i (z - s0))
      (fun i _ => (hWid i).comp (differentiable_id.sub_const s0))
    rw [Finset.prod_fn] at this
    exact this
  · show (cb : ℂ) * (cμ : ℂ) * ∏ i, Wi i (s0 - s0) = gi T
    rw [hval, sub_self]
    simp only [hWi0]
    rw [hcdef]
    simp only [mul_assoc]
    congr 2
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : 2 * Real.pi / |2 * (Real.pi * l i)| = |l i|⁻¹ := by
      rw [← mul_assoc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      field_simp
    rw [h2, heg]
  · have hzi : ∀ i, σ₀ i < (z - s0).re := by
      intro i
      have h1 : (z - s0).re = z.re - ((M : ℝ) - n) / 2 := by
        rw [hs0]; simp
      have h2 : σ₀ i ≤ ∑ j, |σ₀ j| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |σ₀ j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i))
      rw [h1]; linarith
    have hint : ∀ i, Integrable (fw (ε i) (l i) (P i) (ygAll σ θ g T i) (z - s0)) :=
      fun i => (hσ₀ i _ (hzi i)).1
    obtain ⟨h1, h2⟩ := integral_whI σ hCM ψ θ l hP J ε fr hfr g P μ eC heC cμ hcμ ν eb heb cb hcb T z hint
    refine ⟨h1, ?_⟩
    rw [h2]
    show (cb : ℂ) * (cμ : ℂ) * ∏ i, Wi i (z - s0) = _
    congr 1
    exact Finset.prod_congr rfl fun i _ => (hσ₀ i _ (hzi i)).2
