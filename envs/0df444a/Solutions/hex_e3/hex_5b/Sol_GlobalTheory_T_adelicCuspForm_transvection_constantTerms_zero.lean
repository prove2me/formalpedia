-- Prove2me | solution 1 for GlobalTheory.T.adelicCuspForm_transvection_constantTerms_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:03:42.311683+00:00
-- url     : https://prove2.me/submissions/edd94a03-ba21-48c4-ba4f-8675555da7b3

import Mathlib
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCuspFormTransvectionConstantTermsZero
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_16.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCuspFormTransvectionConstantTermsZeroStatement
import Theorems.hex_d2.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_borelHA
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_3b.hex_6f.Thm_Formalism_L2_Pj_adel_muPin
import Theorems.hex_8c.hex_2f.Thm_Formalism_L2_Pj_pnorm_eq_of_unit
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_3a.hex_c1.Thm_GlobalTheory_AdeleDiscrete_exists_nhds_zero_principal_eq_zero
import Theorems.hex_f6.hex_45.Thm_GlobalTheory_AdelicUnitaryTop_lcsc_adelicUnitary
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_33.hex_f3.Thm_GlobalTheory_FockCompare_RealChart_sqrtMinusD_ne
import Theorems.hex_2e.hex_ba.Thm_GlobalTheory_FockCompare_RealChart_star_sqrtMinusD
import Theorems.hex_c2.hex_9b.Thm_GlobalTheory_HolDict_BackHol_archM_mul
import Theorems.hex_d6.hex_29.Thm_GlobalTheory_HolDict_BackHol_archM_of_fin
import Theorems.hex_8d.hex_df.Thm_GlobalTheory_HolDict_BackHol_continuous_archM
import Theorems.hex_26.hex_88.Thm_GlobalTheory_HolDict_BackHol_holSec_of_isSec
import Theorems.hex_2c.hex_ce.Thm_GlobalTheory_HolDict_BackHol_topGroup
import Theorems.hex_1a.hex_83.Thm_GlobalTheory_HolDict_FdDom_dom_iff_frDoms
import Theorems.hex_5c.hex_81.Thm_GlobalTheory_HolDict_TransvCusp_exists_isIso
import Theorems.hex_eb.hex_21.Thm_GlobalTheory_HolDict_TransvCusp_exists_mean_zero
import Theorems.hex_70.hex_6b.Thm_GlobalTheory_HolDict_TransvCusp_exists_rat
import Theorems.hex_da.hex_02.Thm_GlobalTheory_HolDict_TransvCusp_flowMat_eq_transv
import Theorems.hex_1b.hex_17.Thm_GlobalTheory_HolDict_TransvCusp_mul_transv
import Theorems.hex_89.hex_02.Thm_GlobalTheory_HolDict_TransvCusp_setIntegral_eq_zero_of_means
import Theorems.hex_c3.hex_89.Thm_GlobalTheory_HolDict_TransvGroup_exists_equiv
import Theorems.hex_e5.hex_0c.Thm_GlobalTheory_HolDict_TransvGroup_exists_lift
import Theorems.hex_4f.hex_ea.Thm_GlobalTheory_HolDict_TransvGroup_fixes
import Theorems.hex_6d.hex_00.Thm_GlobalTheory_HolDict_TransvGroup_inZe_archM
import Theorems.hex_e0.hex_d2.Thm_GlobalTheory_HolDict_TransvGroup_mem_ZI
import Theorems.hex_ea.hex_52.Thm_GlobalTheory_HolDict_TransvGroup_nilM_ne
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_HolDict_frDoms_open_preconnected_stable
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_e7.hex_ab.Thm_GlobalTheory_T_discreteSeriesModel_unitary_irreducible_orthonormal
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_T_flagDomain_frames_eq_gramFrames_unitary
import Theorems.hex_36.hex_e1.Thm_GlobalTheory_TransvMeasure_continuous_proj
import Theorems.hex_e8.hex_80.Thm_GlobalTheory_TransvMeasure_exists_finite_projection_mat
import Theorems.hex_18.hex_22.Thm_GlobalTheory_TransvMeasure_exists_sub_mem_of_isOpen
import Theorems.hex_27.hex_c8.Thm_GlobalTheory_TransvMeasure_measure_ne_top_of_cocompact
import Theorems.hex_af.hex_df.Thm_GlobalTheory_TransvMeasure_proj_smul
import Theorems.hex_3e.hex_05.Thm_GlobalTheory_countable_of_discrete_subgroup
import Theorems.hex_fe.hex_54.Thm_GlobalTheory_exists_isFundamentalDomain_subgroup
import Theorems.hex_bb.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_det_flowMat
import Theorems.hex_1e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flowMat_mul
import Theorems.hex_96.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_flow
import Theorems.hex_1d.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_flow_real_mem_dom
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvCusp
section
open ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7}
theorem archM_mul (V : HSp D) (th : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (g g' : GA D V) :
    archM V th (g * g') = archM V th g * archM V th g' := by
  unfold archM
  rw [map_mul, Units.val_mul, Matrix.map_mul]
end
end GlobalTheory.HolDict.TransvCusp
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Ring
variable {A : Type} [CommRing A] {n : ℕ}
end Ring
end GlobalTheory.HolDict.TransvGroup
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Main
open GlobalTheory.FockCompare
variable {D : D7}
end Main
end GlobalTheory.HolDict.TransvGroup
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Ring
variable {A : Type} [CommRing A] {n : ℕ}
end Ring
end GlobalTheory.HolDict.TransvGroup
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Main
open GlobalTheory.FockCompare
variable {D : D7}
end Main
end GlobalTheory.HolDict.TransvGroup
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Main
open GlobalTheory.FockCompare
variable {D : D7}
end Main
end GlobalTheory.HolDict.TransvGroup
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvGroup
section Main
open GlobalTheory.FockCompare
variable {D : D7}
theorem transvection_group : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ ξ, IsoVec V ξ → (∃ e : Multiplicative (AF D.host.F) ≃ₜ* ZI V ξ, (∀ a, ((e a : ZI V ξ) : GA D V) ∈ GQ V ↔ Multiplicative.toAdd a ∈ Set.range (algebraMap D.host.F (AF D.host.F)))) ∧ IsClosed (ZI V ξ : Set (GA D V)) ∧ (∀ z ∈ ZI V ξ, ∀ τ, InZe (gramAt D V τ) (fun i => tauE D τ (ξ i)) (archM V (θ τ) z)) ∧ (∀ m : D.what₂.Tau → Mt V.rank, (∀ τ, InZe (gramAt D V τ) (fun i => tauE D τ (ξ i)) (m τ)) → ∃ z ∈ ZI V ξ, z ∈ GinfC V ∧ ∀ τ, archM V (θ τ) z = m τ) ∧ ∀ z ∈ ZI V ξ, (matHom V z).1.mulVec (fun i => incA D (ξ i)) = fun i => incA D (ξ i) := by
  intro D θ V hθ ξ h
  haveI : Module.Finite D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  haveI : T2Space (HA (AF D.host.F) D.sp.cm.sig V.gram) :=
    (GlobalTheory.AdelicUnitaryTop.lcsc_adelicUnitary D.host.F D.host.E D.sp.cm.sig V.rank V.gram).2.2
  obtain ⟨i, j, hij⟩ := nilM_ne h
  obtain ⟨h1, h2⟩ := exists_equiv (AF D.host.F) D.sp.cm.sig (nilM_sq h) (nilM_adj V ξ) (sig_sqrt D)
    (RealChart.sqrtMinusD_ne D) hij (ZI V ξ) (mem_ZI h)
  exact ⟨h1, h2, fun z hz τ => inZe_archM hθ h hz τ, exists_lift hθ h, fun z hz => fixes h hz⟩
end Main
end GlobalTheory.HolDict.TransvGroup
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.BackHol
variable {D : D7}
theorem continuous_of_holAd {θ : InfFam D} (hθ : IsInfFam θ) {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S}
    (hM : HolShape M) {w : D.what₂.Tau → Fin V.rank → ℤ} {φ : GA D V → ℂ} (hφ : HolAd θ M w φ)
    (U : Subgroup (GA D V)) (hU : IsOpen (U : Set (GA D V))) (hl : ∀ k ∈ U, k ∈ GfC V → ∀ g, φ (g * k) = φ g) :
    Continuous φ := by
  classical
  haveI := topGroup V
  obtain ⟨L, hL1, -, hLc, hUG, hLa, -, hdec, hcomm, -⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  have horth : ∀ τ, OrthFr (gramAt D V τ) (nNeg (M.ε τ)) (x0Mat M τ) := fun τ =>
    ((GlobalTheory.T.discreteSeriesModel_unitary_irreducible_orthonormal D V S M τ).2.2.2 hM).1
  obtain ⟨-, -, hst, hx0⟩ := GlobalTheory.HolDict.frDoms_open_preconnected_stable V.rank D.what₂.Tau (gramAt D V) (fun τ => nNeg (M.ε τ)) (x0Mat M) horth
  rw [continuous_iff_continuousAt]
  intro h
  obtain ⟨f, ⟨P, ⟨hPd, -⟩, hfP⟩, hf⟩ := hφ h
  let A : GA D V → D.what₂.Tau → Mt V.rank := fun g τ => archM V (θ τ) (h⁻¹ * g)
  have hA : Continuous A := continuous_pi fun τ =>
    (continuous_archM V (hθ τ)).comp (continuous_const.mul continuous_id)
  have hAU : ∀ g, A g ∈ UG (gramAt D V) := fun g => hUG _
  have hu : Continuous fun g => L (A g) := hLc.comp_continuous hA hAU
  have ha : Continuous fun g => (L (A g))⁻¹ * (h⁻¹ * g) := hu.inv.mul (continuous_const.mul continuous_id)
  have hafin : ∀ g, (L (A g))⁻¹ * (h⁻¹ * g) ∈ GfC V := by
    intro g
    obtain ⟨a, ha, u, hu, e⟩ := hdec (h⁻¹ * g)
    have e1 : A g = fun τ => archM V (θ τ) u := by
      funext τ
      show archM V (θ τ) (h⁻¹ * g) = _
      rw [e, archM_mul, archM_of_fin V _ ha, one_mul]
    rw [e1, hLa u hu, e, hcomm a ha u hu, inv_mul_cancel_left]
    exact ha
  have hah : (L (A h))⁻¹ * (h⁻¹ * h) ∈ U := by
    have e1 : A h = fun τ => archM V (θ τ) 1 := by
      funext τ
      show archM V (θ τ) (h⁻¹ * h) = _
      rw [inv_mul_cancel]
    rw [e1, hLa 1 (one_mem _)]
    simpa using U.one_mem
  have hN : {g | (L (A g))⁻¹ * (h⁻¹ * g) ∈ U} ∈ 𝓝 h := (hU.preimage ha).mem_nhds hah
  have hx : Continuous fun g => (fun τ => (A g τ * x0Mat M τ : Mt V.rank) : D.what₂.Tau → Fin V.rank → Fin V.rank → ℂ) :=
    continuous_pi fun τ => ((continuous_apply τ).comp hA).matrix_mul continuous_const
  have hmem : ∀ g, (fun τ => (A g τ * x0Mat M τ : Mt V.rank) : D.what₂.Tau → Fin V.rank → Fin V.rank → ℂ) ∈
      frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)) := by
    intro g
    have := hst _ (hAU g) (fun _ => 1) (fun _ => ⟨by simp, fun a c hac => Matrix.one_apply_ne hac.ne'⟩) _ hx0
    simp only [Matrix.mul_one] at this
    exact this
  have hc := hPd.continuousOn.comp_continuous hx hmem
  refine hc.continuousAt.congr ?_
  filter_upwards [hN] with g hg
  have e : g = h * L (A g) * ((L (A g))⁻¹ * (h⁻¹ * g)) := by group
  have e2 : (fun τ => archM V (θ τ) (L (A g))) = A g := funext (hL1 _ (hAU g)).2
  conv_rhs => rw [e, hl _ hg (hafin g), hf _ (hL1 _ (hAU g)).1, e2, hfP _ (hAU g)]
  rfl
end GlobalTheory.HolDict.BackHol
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.BackHol
variable {D : D7}
theorem holForm_adel : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, (∀ k, (X k).IsBddSec (la k) (P k)) → HolForm θ M w (Kf : Set (GA D V)) (fun _ => 1) (adel V dict (muPin V dict mu c) P) := by
  classical
  intro D θ V S M w r hr Comp X la dict mu c Kf hM G P hP
  have hfd := GlobalTheory.T.flagDomain_frames_eq_gramFrames_unitary D θ V S M w r hr Comp X la dict mu c Kf hM G
  subst hr
  obtain ⟨th, -, hl, hk, -, hdom, -⟩ := G.unif
  obtain ⟨hmul, hnorm, hrat, hunit⟩ := G.muUnit
  have hsec : ∀ k, (X k).IsSec (la k) (P k) := fun k => (hP k).1
  have hinv : ∀ k, ∀ γ ∈ (X k).Γ, ∀ x ∈ (X k).dom, P k (ReciprocityTheory.ChartRestriction.G.FD.lact γ x) = P k x := by
    intro k γ hγ x hx
    rw [(hsec k).2.2 γ hγ x hx, G.chi k γ hγ, one_mul]
  have hlev : ∀ k ∈ Kf, ∀ g, adel V dict (muPin V dict mu c) P (g * k) = adel V dict (muPin V dict mu c) P g := by
    intro k hk' g
    obtain ⟨γ', hγ', he⟩ := hk k hk' g
    rw [adel_muPin, adel_muPin, he, hmul, G.muK k hk', mul_one]
    exact congrArg _ (hinv _ γ' hγ' _ (hdom g))
  have hhol : HolAd θ M w (adel V dict (muPin V dict mu c) P) := by
    obtain ⟨L, -, -, -, hUG, -⟩ := GlobalTheory.RealLift.exists_real_lift D θ V G.inf
    have horth : ∀ τ, OrthFr (gramAt D V τ) (nNeg (M.ε τ)) (x0Mat M τ) := fun τ =>
      ((GlobalTheory.T.discreteSeriesModel_unitary_irreducible_orthonormal D V S M τ).2.2.2 hM).1
    obtain ⟨-, -, hst, hx0⟩ := GlobalTheory.HolDict.frDoms_open_preconnected_stable V.rank D.what₂.Tau (gramAt D V) (fun τ => nNeg (M.ε τ)) (x0Mat M) horth
    have hst' : ∀ u ∈ UG (gramAt D V), ∀ x ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)),
        (fun τ => (u τ * Matrix.of (x τ) : Mt V.rank)) ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)) := by
      intro u hu x hx
      have := hst u hu (fun _ => 1) (fun _ => ⟨by simp, fun a c hac => Matrix.one_apply_ne hac.ne'⟩) _ hx
      simp only [Matrix.mul_one] at this
      exact this
    obtain ⟨m, hmu, hw⟩ := G.wt
    intro h
    obtain ⟨γ, -, -, hγ⟩ := G.base.2.2 h
    obtain ⟨e, he, hed, -⟩ := hfd (dict h).1
    have hA : ∀ x ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)),
        trFr e (fun ρ => archM V (θ ρ) (γ * h)) x ∈ (X (dict h).1).dom := by
      intro x hx
      rw [hed]
      have h1 := hst' _ (hUG (γ * h)) x hx
      have h2 : (fun ρ a b => trFr e (fun ρ => archM V (θ ρ) (γ * h)) x (e ρ) (Fin.cast rfl a) (Fin.cast rfl b)) =
          fun τ => (archM V (θ τ) (γ * h) * Matrix.of (x τ) : Mt V.rank) := by
        funext ρ a b
        simp only [trFr, Equiv.symm_apply_apply, Fin.cast_eq_self]
      rw [h2]
      exact h1
    have hs := holSec_of_isSec (X (dict h).1) (la _) (P _) (hsec _) e (gramAt D V) (fun τ => nNeg (M.ε τ))
      (fun ρ => archM V (θ ρ) (γ * h)) hA m w (fun ρ a => hw _ ρ (e ρ) (he ρ) a)
      (c (dict h).1 * mu h * (∏ ρ, (x0Mat M ρ).det ^ m ρ)⁻¹)
    refine ⟨_, ⟨_, hs, fun _ _ => rfl⟩, fun u hu => ?_⟩
    obtain ⟨γ', hγ', x, hx, hxe⟩ := hγ u hu
    have hxe' : x = trFr e (fun ρ => archM V (θ ρ) (γ * h))
        (fun ρ => (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)) := by
      funext τ
      have h1 := hxe (e.symm τ) τ (by rw [← he, Equiv.apply_symm_apply])
      rw [archM_mul, Matrix.mul_assoc] at h1
      funext a b
      exact congrFun (congrFun h1 a) b
    have hxd : x ∈ (X (dict h).1).dom := by
      rw [hxe']
      exact hA _ (hst' _ (hUG u) _ hx0)
    have hne : (∏ ρ, (x0Mat M ρ).det ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun ρ _ => zpow_ne_zero _ (hx0 ρ).1
    have e3 : (∏ ρ, (Matrix.of (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)).det ^ m ρ) =
        mu u * ∏ ρ, (x0Mat M ρ).det ^ m ρ := by
      rw [hmu u hu, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [← mul_zpow, ← Matrix.det_mul]
      rfl
    rw [adel_muPin, hx, hmul]
    show c (dict h).1 * (mu h * mu u) * P (dict h).1 (ReciprocityTheory.ChartRestriction.G.FD.lact γ' x) =
      c (dict h).1 * mu h * (∏ ρ, (x0Mat M ρ).det ^ m ρ)⁻¹ *
        (∏ ρ, (Matrix.of (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)).det ^ m ρ) *
        P (dict h).1 (trFr e (fun ρ => archM V (θ ρ) (γ * h))
          (fun ρ => (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)))
    rw [hinv _ γ' hγ' x hxd, ← hxe', e3]
    field_simp
  obtain ⟨U, hU, hUK⟩ := G.levOpen
  have hlU : ∀ k ∈ U, k ∈ GfC V → ∀ g,
      adel V dict (muPin V dict mu c) P (g * k) = adel V dict (muPin V dict mu c) P g :=
    fun k h1 h2 => hlev k (hUK k h1 h2)
  refine ⟨⟨fun γ hγ g => ?_, ⟨U, hU, hlU⟩, continuous_of_holAd G.inf hM hhol U hU hlU⟩, ?_,
    fun k hk' g => by rw [hlev k hk' g, one_mul], hhol⟩
  · obtain ⟨γ', hγ', he⟩ := hl γ hγ g
    rw [adel_muPin, adel_muPin, he, hmul, hrat γ hγ, one_mul]
    exact congrArg _ (hinv _ γ' hγ' _ (hdom g))
  · haveI := G.fin
    choose B hB using fun k => (hP k).2
    obtain ⟨B₀, hB₀⟩ := (Set.finite_range B).bddAbove
    obtain ⟨C, hC⟩ := G.cBdd
    refine ⟨C * B₀, fun g => ?_⟩
    rw [adel_muPin, norm_mul, norm_mul, hnorm, mul_one,
      ← pnorm_eq_of_unit (X (dict g).1) (la (dict g).1) (P (dict g).1) (dict g).2 (hunit g)]
    have h0 : 0 ≤ (X (dict g).1).pnorm (la (dict g).1) (P (dict g).1) (dict g).2 := by
      rw [pnorm_eq_of_unit _ _ _ _ (hunit g)]
      exact norm_nonneg _
    exact mul_le_mul (hC _) ((hB _ _ (hdom g)).trans (hB₀ ⟨_, rfl⟩)) h0 ((norm_nonneg _).trans (hC (dict g).1))
end GlobalTheory.HolDict.BackHol
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.holomorphicAdelicForm_of_boundedSection : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, (∀ k, (X k).IsBddSec (la k) (P k)) → HolForm θ M w (Kf : Set (GA D V)) (fun _ => 1) (adel V dict (muPin V dict mu c) P) := by
  first | exact @GlobalTheory.HolDict.BackHol.holForm_adel | exact GlobalTheory.HolDict.BackHol.holForm_adel | (intros; apply GlobalTheory.HolDict.BackHol.holForm_adel <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.adelicTransvectionSubgroup_eq_adeles_closed : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ ξ, IsoVec V ξ → (∃ e : Multiplicative (AF D.host.F) ≃ₜ* ZI V ξ, (∀ a, ((e a : ZI V ξ) : GA D V) ∈ GQ V ↔ Multiplicative.toAdd a ∈ Set.range (algebraMap D.host.F (AF D.host.F)))) ∧ IsClosed (ZI V ξ : Set (GA D V)) ∧ (∀ z ∈ ZI V ξ, ∀ τ, InZe (gramAt D V τ) (fun i => tauE D τ (ξ i)) (archM V (θ τ) z)) ∧ (∀ m : D.what₂.Tau → Mt V.rank, (∀ τ, InZe (gramAt D V τ) (fun i => tauE D τ (ξ i)) (m τ)) → ∃ z ∈ ZI V ξ, z ∈ GinfC V ∧ ∀ τ, archM V (θ τ) z = m τ) ∧ ∀ z ∈ ZI V ξ, (matHom V z).1.mulVec (fun i => incA D (ξ i)) = fun i => incA D (ξ i) := by
  first | exact @GlobalTheory.HolDict.TransvGroup.transvection_group | exact GlobalTheory.HolDict.TransvGroup.transvection_group | (intros; apply GlobalTheory.HolDict.TransvGroup.transvection_group <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TransvMeasure
variable {D : D7}
theorem exists_finite_projection (V : HSp D) : ∃ p : GA D V →* GA D V, Continuous p ∧ (∀ g, p g ∈ GfC V) ∧
    (∀ g, g * (p g)⁻¹ ∈ GinfC V) ∧ ∀ ξ, ∀ g ∈ ZI V ξ, p g ∈ ZI V ξ := by
  obtain ⟨p, ε, h1, h2, hm⟩ := exists_finite_projection_mat V
  have : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
  have : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) _
  have i0 := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig V.gram
  have hc : Continuous fun h : GA D V => (matHom V h).1 :=
    Units.continuous_val.comp (continuous_subtype_val (p := (· ∈ HR (AF D.host.F) D.sp.cm.sig V.gram)))
  have hc' : Continuous fun g : GA D V => (matHom V (p g)).1 :=
    (continuous_proj (R := AE D) ε hc).congr fun g => (hm g).symm
  refine ⟨p, ?_, h1, fun g => ?_, fun ξ g hg => ?_⟩
  · have h3 : Continuous fun g : GA D V => matHom V (p g) := by
      refine Units.continuous_iff.2 ⟨hc', (hc'.comp (continuous_inv (G := GA D V))).congr fun g => ?_⟩
      rw [Function.comp_apply, map_inv, map_inv]
    exact continuous_induced_rng.2 h3
  · change finHom V (g * (p g)⁻¹) = 1
    rw [map_mul, map_inv, h2 g, mul_inv_cancel]
  · have : ZI V ξ ≤ (ZI V ξ).comap p := by
      refine (Subgroup.closure_le _).2 ?_
      rintro g ⟨a, ha⟩
      exact Subgroup.subset_closure ⟨ε * a, proj_smul ε a (hm g) ha⟩
    exact this hg
end GlobalTheory.TransvMeasure
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TransvMeasure
section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
theorem exists_fundamentalDomain_subset [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] {K : Set G}
    (hK : IsClosed K) (hcov : ∀ x : G, ∃ γ ∈ Γ, γ * x ∈ K) (μ : Measure G) :
    ∃ S ⊆ K, IsFundamentalDomain Γ S μ := by
  classical
  have := GlobalTheory.countable_of_discrete_subgroup Γ
  obtain ⟨D, hD, hu, -⟩ := GlobalTheory.exists_isFundamentalDomain_subgroup Γ
  obtain ⟨c, hc⟩ := exists_injective_nat Γ
  let S : Set G := K ∩ ⋃ g : Γ, ((fun y => g • y) ⁻¹' D ∩ ⋂ h : Γ, ⋂ _ : c h < c g, ((fun y => (h⁻¹ * g) • y) ⁻¹' K)ᶜ)
  have hS : ∀ y, y ∈ S ↔ y ∈ K ∧ ∃ g : Γ, g • y ∈ D ∧ ∀ h : Γ, c h < c g → (h⁻¹ * g) • y ∉ K := fun y => by
    simp only [S, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
  refine ⟨S, Set.inter_subset_left, IsFundamentalDomain.mk' (MeasurableSet.nullMeasurableSet ?_) fun x => ?_⟩
  · exact hK.measurableSet.inter <| MeasurableSet.iUnion fun g => (measurable_const_smul g hD).inter <|
      MeasurableSet.iInter fun h => MeasurableSet.iInter fun _ => (measurable_const_smul _ hK.measurableSet).compl
  · obtain ⟨d, hd, hdu⟩ := hu x
    have hex : ∃ n, ∃ g : Γ, c g = n ∧ (g⁻¹ * d) • x ∈ K := by
      obtain ⟨γ, hγ, h⟩ := hcov x
      refine ⟨_, d * (⟨γ, hγ⟩ : Γ)⁻¹, rfl, ?_⟩
      rw [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
      exact h
    obtain ⟨g, hg, hgK⟩ := Nat.find_spec hex
    refine ⟨g⁻¹ * d, (hS _).2 ⟨hgK, g, ?_, fun h hh hK' => ?_⟩, fun k hk => ?_⟩
    · rw [smul_smul, mul_inv_cancel_left]; exact hd
    · refine Nat.find_min hex (hg ▸ hh) ⟨h, rfl, ?_⟩
      rwa [smul_smul, mul_assoc, mul_inv_cancel_left] at hK'
    · obtain ⟨hkK, g', h1, h2⟩ := (hS _).1 hk
      rw [smul_smul] at h1
      have e : g' * k = d := hdu _ h1
      have ek : k = g'⁻¹ * d := by rw [← e, inv_mul_cancel_left]
      have hle : Nat.find hex ≤ c g' := Nat.find_min' hex ⟨g', rfl, ek ▸ hkK⟩
      rcases hle.eq_or_lt with h | h
      · rw [ek, hc (hg.trans h)]
      · refine (h2 g (hg ▸ h) ?_).elim
        rw [smul_smul, mul_assoc, e]
        exact hgK
end General
end GlobalTheory.TransvMeasure
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TransvMeasure
variable {D : D7}
theorem transvection_measure : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ ξ, IsoVec V ξ → (∃ (μ : Measure (ZI V ξ)) (𝓕 : Set (ZI V ξ)), μ.IsHaarMeasure ∧ IsFundamentalDomain ((GQ V).subgroupOf (ZI V ξ)) 𝓕 μ ∧ IsCompact (closure 𝓕)) ∧ (∀ (μ : Measure (ZI V ξ)) (𝓕 : Set (ZI V ξ)), μ.IsHaarMeasure → IsFundamentalDomain ((GQ V).subgroupOf (ZI V ξ)) 𝓕 μ → μ 𝓕 ≠ 0 ∧ μ 𝓕 ≠ ⊤) ∧ ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∀ z ∈ ZI V ξ, ∃ γ ∈ ZI V ξ, γ ∈ GQ V ∧ ∃ u ∈ ZI V ξ, u ∈ GinfC V ∧ ∃ k ∈ ZI V ξ, k ∈ GfC V ∧ k ∈ U ∧ z = γ * u * k := by
  intro D θ V hθ ξ hξ
  obtain ⟨⟨e, he⟩, -⟩ := GlobalTheory.T.adelicTransvectionSubgroup_eq_adeles_closed D θ V hθ ξ hξ
  have i0 := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig V.gram
  have i4 := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.borelHA D.sp.cm.sig V.gram
  obtain ⟨-, i2, i3⟩ := GlobalTheory.AdelicUnitaryTop.lcsc_adelicUnitary D.host.F D.host.E D.sp.cm.sig V.rank V.gram
  have : LocallyCompactSpace (Multiplicative (AF D.host.F)) := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele _
  have : LocallyCompactSpace (ZI V ξ) := e.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have : BorelSpace (ZI V ξ) := Subtype.borelSpace _
  have : SecondCountableTopology (ZI V ξ) := TopologicalSpace.Subtype.secondCountableTopology _
  have hd : DiscreteTopology ((GQ V).subgroupOf (ZI V ξ)) := by
    obtain ⟨U, hU, hx⟩ := GlobalTheory.AdeleDiscrete.exists_nhds_zero_principal_eq_zero D.host.F
    refine discreteTopology_of_isOpen_singleton_one ?_
    rw [isOpen_singleton_iff_nhds_eq_pure]
    refine le_antisymm (Filter.le_pure_iff.2 ?_) (pure_le_nhds _)
    have hc : ContinuousAt (fun x : (GQ V).subgroupOf (ZI V ξ) => Multiplicative.toAdd (e.symm x)) 1 :=
      (continuous_toAdd.comp (e.symm.continuous.comp continuous_subtype_val)).continuousAt
    refine Filter.mem_of_superset (hc.preimage_mem_nhds (by simpa using hU)) ?_
    rintro ⟨z, hz⟩ hy
    obtain ⟨a, rfl⟩ := e.surjective z
    obtain ⟨x, hxa⟩ := (he a).1 hz
    have hy' : Multiplicative.toAdd a ∈ U := by simpa using hy
    have h0 : x = 0 := hx x (hxa ▸ hy')
    have : a = 1 := by
      rw [h0, map_zero] at hxa
      exact Multiplicative.toAdd.injective hxa.symm
    subst this
    exact Subtype.ext (map_one e)
  have := GlobalTheory.countable_of_discrete_subgroup ((GQ V).subgroupOf (ZI V ξ))
  obtain ⟨K, hK, hKx⟩ := GlobalTheory.AdeleCocompact.exists_compact_adele D.host.F
  have hK' : IsCompact ((fun a => e (Multiplicative.ofAdd a)) '' K) :=
    hK.image (e.continuous.comp continuous_ofAdd)
  have hcov : ∀ z : ZI V ξ, ∃ γ ∈ (GQ V).subgroupOf (ZI V ξ), γ * z ∈ (fun a => e (Multiplicative.ofAdd a)) '' K := by
    intro z
    obtain ⟨a, rfl⟩ := e.surjective z
    obtain ⟨x, hx⟩ := hKx a.toAdd
    refine ⟨e (Multiplicative.ofAdd (algebraMap _ _ (-x))), (he _).2 ⟨-x, rfl⟩, _, hx, ?_⟩
    beta_reduce
    rw [← map_mul, map_neg, sub_eq_neg_add]
    rfl
  refine ⟨?_, fun μ 𝓕 hμ h𝓕 => ⟨h𝓕.measure_ne_zero (NeZero.ne μ), measure_ne_top_of_cocompact _ hK' hcov μ h𝓕⟩,
    fun U hU z hz => ?_⟩
  · obtain ⟨S, hS, h⟩ := exists_fundamentalDomain_subset _ hK'.isClosed hcov Measure.haar
    exact ⟨Measure.haar, S, inferInstance, h, hK'.closure_of_subset hS⟩
  · obtain ⟨p, hp, h1, h2, h3⟩ := exists_finite_projection V
    let f : Multiplicative (AF D.host.F) →* GA D V := p.comp ((ZI V ξ).subtype.comp e.toMulEquiv.toMonoidHom)
    have hf : Continuous f := hp.comp (continuous_subtype_val.comp e.continuous)
    obtain ⟨a, ha⟩ := e.surjective ⟨z, hz⟩
    obtain ⟨x, hx⟩ := exists_sub_mem_of_isOpen D.host.F (Subgroup.toAddSubgroup' (U.comap f))
      (hU.preimage (hf.comp continuous_ofAdd)) a.toAdd
    set k : ZI V ξ := e (Multiplicative.ofAdd (a.toAdd - algebraMap _ _ x)) with hk
    have hkU : p k ∈ U := hx
    refine ⟨e (Multiplicative.ofAdd (algebraMap _ _ x)), SetLike.coe_mem _, (he _).2 ⟨x, rfl⟩,
      k * (p k)⁻¹, mul_mem k.2 (inv_mem (h3 ξ _ k.2)), h2 _, p k, h3 ξ _ k.2, h1 _, hkU, ?_⟩
    rw [mul_assoc, inv_mul_cancel_right, hk, ← Subgroup.coe_mul, ← map_mul, ← ofAdd_add, add_sub_cancel,
      ofAdd_toAdd, ha]
end GlobalTheory.TransvMeasure
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.transvectionSubgroup_cocompact_haar_fundamentalDomain : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ ξ, IsoVec V ξ → (∃ (μ : Measure (ZI V ξ)) (𝓕 : Set (ZI V ξ)), μ.IsHaarMeasure ∧ IsFundamentalDomain ((GQ V).subgroupOf (ZI V ξ)) 𝓕 μ ∧ IsCompact (closure 𝓕)) ∧ (∀ (μ : Measure (ZI V ξ)) (𝓕 : Set (ZI V ξ)), μ.IsHaarMeasure → IsFundamentalDomain ((GQ V).subgroupOf (ZI V ξ)) 𝓕 μ → μ 𝓕 ≠ 0 ∧ μ 𝓕 ≠ ⊤) ∧ ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∀ z ∈ ZI V ξ, ∃ γ ∈ ZI V ξ, γ ∈ GQ V ∧ ∃ u ∈ ZI V ξ, u ∈ GinfC V ∧ ∃ k ∈ ZI V ξ, k ∈ GfC V ∧ k ∈ U ∧ z = γ * u * k := by
  first | exact @GlobalTheory.TransvMeasure.transvection_measure | exact GlobalTheory.TransvMeasure.transvection_measure | (intros; apply GlobalTheory.TransvMeasure.transvection_measure <;> assumption)
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDict.TransvCusp
open ReciprocityTheory.ChartRestriction.G.FD
theorem zCusp_adel : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, IsHolCusp X la P → ZCusp V (adel V dict (muPin V dict mu c) P) := by
  intro D θ V S M w r hr Comp X la dict mu c Kf hM hG P hP ξ hξ μ 𝓕 hμ h𝓕 g
  subst hr
  have hθ := hG.inf
  obtain ⟨⟨hleft, ⟨U, hU, hlev⟩, hcont⟩, ⟨C, hC⟩, -, -⟩ :=
    GlobalTheory.T.holomorphicAdelicForm_of_boundedSection D θ V S M w _ rfl Comp X la dict mu c Kf hM hG P fun k => (hP k).1
  set φ := adel V dict (muPin V dict mu c) P with hφ
  obtain ⟨-, -, -, hB, hT, -, hQ⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  obtain ⟨L, hL1, -, hLc, hLU, hLL, -, -, -, hH⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  obtain ⟨⟨eZ, -⟩, -, hZ1, hZ2, -⟩ := GlobalTheory.HolDict.TransvGroup.transvection_group D θ V hθ ξ hξ
  obtain ⟨-, hfin, hdec⟩ := GlobalTheory.T.transvectionSubgroup_cocompact_haar_fundamentalDomain D θ V hθ ξ hξ
  obtain ⟨e, he, -, -⟩ := FdDom.dom_iff_frDoms D θ V S M w _ rfl Comp X la dict mu c Kf hM hG (dict g).1
  have hcomm : ∀ a b : ZI V ξ, a * b = b * a := fun a b => by
    obtain ⟨a, rfl⟩ := eZ.surjective a
    obtain ⟨b, rfl⟩ := eZ.surjective b
    rw [← map_mul, ← map_mul, mul_comm]
  obtain ⟨γ, hγ, hfr, hbase⟩ := hG.base.2.2 g
  obtain ⟨m, hm, hγm⟩ := exists_rat hθ hγ
  have hGm : (X (dict g).1).Gm = -V.gramᵀ := (hG.model _).1
  obtain ⟨N, hN, hiso⟩ := exists_isIso (X (dict g).1) hGm hξ hm
  set ξ' := (N : D.host.E) • (m.1 *ᵥ ξ) with hξ'
  obtain ⟨th, -, -, -, -, hdom, -⟩ := hG.unif
  obtain ⟨B, hB0, hBt, hmean⟩ := exists_mean_zero (X (dict g).1) (la _) (hP _) hiso

  let T : D.what₂.Tau → ℝ → Mt V.rank := fun ρ t =>
    1 + ((t : ℂ) * Complex.I) • vecMulVec (fun i => tauE D ρ (ξ i)) (star (fun i => tauE D ρ (ξ i)) ᵥ* gramAt D V ρ)
  let κ : D.what₂.Tau → ℝ := fun ρ => (X (dict g).1).c (e ρ) * N ^ 2
  have hκ : ∀ ρ, κ ρ ≠ 0 := fun ρ => by
    have h1 : (e ρ).1 (X (dict g).1).ξ0 ≠ 0 := (map_ne_zero _).2 (X (dict g).1).ξ0_ne
    have h2 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    simp only [κ, Data.c]
    positivity
  have hAT : ∀ ρ (s : ℝ), archM V (θ ρ) γ * T ρ (κ ρ * s) = (X (dict g).1).flowMat ξ' (e ρ) s * archM V (θ ρ) γ := by
    intro ρ s
    rw [mul_transv (hLU γ ρ), flowMat_eq_transv _ hGm ξ' (e ρ) s N (archM V (θ ρ) γ *ᵥ fun i => tauE D ρ (ξ i)), he]
    · simp only [κ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
      rfl
    · intro i
      rw [he, hγm, hξ', Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, RingHom.map_mulVec]
      rfl
  have hAdet : ∀ ρ, (archM V (θ ρ) γ).det ≠ 0 := fun ρ h0 => by
    have h1 : (archM V (θ ρ) γ)ᴴ * gramAt D V ρ * archM V (θ ρ) γ = gramAt D V ρ := hLU γ ρ
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, mul_zero] at h2
    exact (hH ρ).2 h2.symm

  have hval : ∀ v ∈ GinfC V, ∀ s : (X (dict g).1).Ψ → ℝ,
      (∀ ρ, archM V (θ ρ) γ * archM V (θ ρ) v = (X (dict g).1).flowMat ξ' (e ρ) (s (e ρ)) * archM V (θ ρ) γ) →
      φ (v * g) = c (dict g).1 * mu g * P (dict g).1 ((X (dict g).1).flow ξ' (fun τ => (s τ : ℂ)) (dict g).2) := by
    intro v hv s hs
    have hv' : g⁻¹ * v * g ∈ GinfC V := (MonoidHom.normal_ker (finHom V)).conj_mem' v hv g
    obtain ⟨γ', hγ', x, hx, hxm⟩ := hbase _ hv'
    have e1 : g * (g⁻¹ * v * g) = v * g := by group
    have e2 : γ * g * (g⁻¹ * v * g) = γ * v * g := by group
    rw [e1] at hx
    rw [e2] at hxm
    have hxf : x = (X (dict g).1).flow ξ' (fun τ => (s τ : ℂ)) (dict g).2 := by
      funext τ
      obtain ⟨ρ, rfl⟩ := e.surjective τ
      have h1 : mat x (e ρ) = archM V (θ ρ) (γ * v * g) * x0Mat M ρ := hxm ρ _ (he ρ)
      have h2 : mat (dict g).2 (e ρ) = archM V (θ ρ) (γ * g) * x0Mat M ρ := hfr ρ _ (he ρ)
      change mat x (e ρ) = _ * mat (dict g).2 (e ρ)
      rw [h1, h2, archM_mul, archM_mul, archM_mul, hs]
      simp only [Matrix.mul_assoc]
    have hmu : mu v = 1 := by
      obtain ⟨ee, hee, -⟩ := hG.wt
      rw [hee v hv]
      refine Finset.prod_eq_one fun ρ _ => ?_
      have h1 := congrArg Matrix.det (hs ρ)
      rw [Matrix.det_mul, Matrix.det_mul, EmbeddingHermitianPairs.det_flowMat _ hiso.2.1, mul_comm] at h1
      rw [mul_right_cancel₀ (hAdet ρ) h1, _root_.one_zpow]
    have hxd : x ∈ (X (dict g).1).dom := hxf ▸ TransvectionPeriodicity.flow_real_mem_dom _ hiso.2.1 s _ (hdom g)
    rw [hφ, adel_muPin, hx, hG.muUnit.1, hmu, one_mul]
    change _ * P (dict g).1 (lact γ' x) = _
    rw [(hP _).1.1.2.2 γ' hγ' x hxd, hG.chi _ γ' hγ', one_mul, hxf]

  let tv : ((X (dict g).1).Ψ → ℝ) → D.what₂.Tau → Mt V.rank := fun s ρ => T ρ (κ ρ * s (e ρ))
  have htv : ∀ s, tv s ∈ UG (gramAt D V) ∧ L (tv s) ∈ ZI V ξ := fun s => by
    obtain ⟨z, hz, hz', hzm⟩ := hZ2 (tv s) fun ρ => ⟨_, rfl⟩
    have : tv s = fun τ => archM V (θ τ) z := funext fun τ => (hzm τ).symm
    rw [this, hLL z hz']
    exact ⟨hLU z, hz⟩
  have htc : Continuous tv := by
    refine continuous_pi fun ρ => ?_
    simp only [tv, T]
    fun_prop
  let u : ((X (dict g).1).Ψ → ℝ) → ZI V ξ := fun s => ⟨L (tv s), (htv s).2⟩
  have hu : Continuous u := (hLc.comp_continuous htc fun s => (htv s).1).subtype_mk _
  have : Countable ((GQ V).subgroupOf (ZI V ξ)) :=
    Function.Injective.countable (f := fun a => (⟨a.1.1, a.2⟩ : GQ V)) fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun y : GQ V => (y : GA D V)) h))
  refine setIntegral_eq_zero_of_means hcomm _ μ 𝓕 h𝓕 (hfin μ 𝓕 hμ h𝓕).2 (fun z => φ ((z : GA D V) * g))
    (hcont.comp (continuous_subtype_val.mul continuous_const)) C (fun z => hC _) (fun a ha z => ?_) u hu B hB0 hBt fun z => ?_
  · change φ ((a : GA D V) * z * g) = _
    rw [mul_assoc]
    exact hleft _ ha _
  · obtain ⟨γ₁, hγ₁, hγ₁', v, hv, hv', k, -, hk, hkU, ez⟩ :=
      hdec (U.comap (MulAut.conj g⁻¹).toMonoidHom) (hU.preimage (by
        change Continuous fun k : GA D V => g⁻¹ * k * g⁻¹⁻¹
        fun_prop)) z z.2
    choose t ht using hZ1 v hv
    let s₀ : (X (dict g).1).Ψ → ℝ := fun τ => t (e.symm τ) / κ (e.symm τ)
    have key : ∀ s, φ (((u s * z : ZI V ξ) : GA D V) * g) = c (dict g).1 * mu g *
        P (dict g).1 ((X (dict g).1).flow ξ' (fun τ => (s τ : ℂ))
          ((X (dict g).1).flow ξ' (fun τ => (s₀ τ : ℂ)) (dict g).2)) := fun s => by
      have h1 : L (tv s) * γ₁ = γ₁ * L (tv s) := congrArg Subtype.val (hcomm (u s) ⟨γ₁, hγ₁⟩)
      have h2 : ((u s * z : ZI V ξ) : GA D V) * g = γ₁ * (L (tv s) * v * g * (g⁻¹ * k * g⁻¹⁻¹)) := by
        change L (tv s) * z * g = _
        rw [ez, ← mul_assoc, ← mul_assoc, h1]
        group
      have hk' : g⁻¹ * k * g⁻¹⁻¹ ∈ GfC V := (MonoidHom.normal_ker (infHom V)).conj_mem k hk g⁻¹
      rw [h2, hleft _ hγ₁', hlev (g⁻¹ * k * g⁻¹⁻¹) hkU hk', hval _ (mul_mem (hL1 _ (htv s).1).1 hv') (s + s₀),
        EmbeddingHermitianPairs.flow_flow _ hiso.2.1]
      · congr 3
        funext τ
        simp
      · intro ρ
        have h3 : archM V (θ ρ) v = T ρ (κ ρ * s₀ (e ρ)) := by
          rw [ht ρ]
          simp only [s₀, Equiv.symm_apply_apply, mul_div_cancel₀ _ (hκ ρ)]
          rfl
        rw [archM_mul, (hL1 _ (htv s).1).2, h3, ← Matrix.mul_assoc, hAT, Matrix.mul_assoc, hAT, ← Matrix.mul_assoc,
          EmbeddingHermitianPairs.flowMat_mul _ hiso.2.1, Pi.add_apply, Complex.ofReal_add]
    simp only [key]
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (hmean _ (TransvectionPeriodicity.flow_real_mem_dom _ hiso.2.1 s₀ _ (hdom g)))
end GlobalTheory.HolDict.TransvCusp
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, IsHolCusp X la P → ZCusp V (adel V dict (muPin V dict mu c) P) := by
  first | exact @GlobalTheory.HolDict.TransvCusp.zCusp_adel | exact GlobalTheory.HolDict.TransvCusp.zCusp_adel | (intros; apply GlobalTheory.HolDict.TransvCusp.zCusp_adel <;> assumption)
