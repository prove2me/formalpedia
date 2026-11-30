-- Prove2me | solution 1 for GlobalTheory.PlaneNormApprox.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:13:48.014476+00:00
-- url     : https://prove2.me/submissions/8b620d65-ea29-462c-8682-418cb08879cb

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_7d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquaringOpenAtOneOfCompleteTwoNeZero
import Definitions.hex_78.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitNormGramDetRationalApproximation
import Theorems.hex_cf.hex_fb.Thm_GlobalTheory_PlaneNormApprox_hR_incl
import Theorems.hex_ef.hex_e3.Thm_GlobalTheory_PlaneNormApprox_hermitianGramDetTwoVectorsTensor_incl
import Theorems.hex_52.hex_37.Thm_GlobalTheory_PlaneNormApprox_sigR_gram2R
import Theorems.hex_34.hex_57.Thm_GlobalTheory_PlaneNormApprox_continuous_hR
import Theorems.hex_59.hex_16.Thm_GlobalTheory_PlaneNormApprox_continuous_gram2R
import Theorems.hex_e9.hex_86.Thm_GlobalTheory_PlaneNormApprox_isOpen_unitNorm
import Theorems.hex_5b.hex_12.Thm_GlobalTheory_PlaneNormApprox_dense_ratVec
import Theorems.hex_7a.hex_8a.Thm_GlobalTheory_PlaneNormApprox_hform_add_smul_right
import Theorems.hex_78.hex_98.Thm_GlobalTheory_PlaneNormApprox_hform_add_smul_left
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_88.hex_83.Thm_GlobalTheory_HermLineZeros_conj_invol
import Theorems.hex_0b.hex_7f.Thm_GlobalTheory_HermLineZeros_hform_expand
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaneNormApprox
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.PlaneNormApprox
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K],
    DenseRange (algebraMap F K) → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    ∀ x y : Fin M → E, hE σ J x x ≠ 0 → ∀ w : Fin M → K ⊗[F] E,
    IsUnitNorm K σ (-(gram2R K σ J (fun i => inclR K (x i)) w)) →
    IsUnitNorm K σ (-(gram2R K σ J w (fun i => inclR K (y i)))) →
    ∃ z : Fin M → E, hE σ J z z ≠ 0 ∧ IsUnitNorm K σ (-(inclR K (gram2E σ J x z))) ∧
      IsUnitNorm K σ (-(inclR K (gram2E σ J z y))) := by
  intro F E _ _ _ _ _ σ h K _ _ _ hd M J hJ x y hxx w h1 h2
  haveI : Module.Finite F E := Module.finite_of_finrank_pos (by rw [h.2.2.1]; norm_num)
  haveI : IsModuleTopology K (K ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (K ⊗[F] E) := IsModuleTopology.isTopologicalRing K _
  have hσ := GlobalTheory.HermLineZeros.conj_invol h
  set xb : Fin M → K ⊗[F] E := fun i => inclR K (x i) with hxb
  set yb : Fin M → K ⊗[F] E := fun i => inclR K (y i) with hyb
  set ι := algebraMap K (K ⊗[F] E) with hι

  set U1 := {v : Fin M → K ⊗[F] E | IsUnitNorm K σ (-(gram2R K σ J xb v))} with hU1def
  set U2 := {v : Fin M → K ⊗[F] E | IsUnitNorm K σ (-(gram2R K σ J v yb))} with hU2def
  have hU1 : IsOpen U1 := isOpen_unitNorm K h
    ((continuous_gram2R K σ J continuous_const continuous_id).neg)
    (fun v => by rw [map_neg, sigR_gram2R K hσ hJ.1])
  have hU2 : IsOpen U2 := isOpen_unitNorm K h
    ((continuous_gram2R K σ J continuous_id continuous_const).neg)
    (fun v => by rw [map_neg, sigR_gram2R K hσ hJ.1])

  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F E)
    (LinearMap.ker_eq_bot.2 (algebraMap F E).injective)
  have hφ1 : φ 1 = 1 := by simpa using LinearMap.congr_fun hφ 1
  let ψ : E →ₗ[F] F := φ ∘ₗ LinearMap.mulLeft F (hE σ J x x)⁻¹
  have hψ : ψ (hE σ J x x) = 1 := by
    change φ ((hE σ J x x)⁻¹ * hE σ J x x) = 1
    rw [inv_mul_cancel₀ hxx, hφ1]
  let lam : K ⊗[F] E →ₗ[K] K := (TensorProduct.AlgebraTensorModule.rid F K K).toLinearMap ∘ₗ ψ.baseChange K
  have hlamι : ∀ e, lam (inclR K e) = algebraMap F K (ψ e) := by
    intro e
    simp [lam, inclR, Algebra.algebraMap_eq_smul_one]
  have hlamA : lam (hR K σ J xb xb) = 1 := by
    rw [hxb, hR_incl, hlamι, hψ, map_one]
  have hlamsmul : ∀ (k : K) (u : K ⊗[F] E), lam (ι k * u) = k * lam u := by
    intro k u
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]

  let wε : K → Fin M → K ⊗[F] E := fun ε => w + ι ε • xb
  have hsig : ∀ ε, sigR K σ (ι ε) = ι ε := sigR_algebraMap' K σ
  have hg1 : ∀ ε, gram2R K σ J xb (wε ε) = gram2R K σ J xb w := by
    intro ε
    simp only [wε, gram2R, hR, hform_add_smul_right, hform_add_smul_left, GlobalTheory.HermLineZeros.hform_expand]
    rw [hsig]
    ring
  have hpoly : ∀ ε, lam (hR K σ J (wε ε) (wε ε)) =
      ε ^ 2 + lam (hR K σ J w xb + hR K σ J xb w) * ε + lam (hR K σ J w w) := by
    intro ε
    have e1 : hR K σ J (wε ε) (wε ε) = hR K σ J w w + ι ε * (hR K σ J w xb + hR K σ J xb w)
        + ι ε * (ι ε * hR K σ J xb xb) := by
      simp only [wε, hR, GlobalTheory.HermLineZeros.hform_expand]
      rw [hsig]
      ring
    rw [e1, map_add, map_add, hlamsmul, hlamsmul, hlamsmul, hlamA]
    ring

  set P : Polynomial K := Polynomial.X ^ 2 + Polynomial.C (lam (hR K σ J w xb + hR K σ J xb w)) * Polynomial.X
    + Polynomial.C (lam (hR K σ J w w)) with hP
  have hP0 : P ≠ 0 := by
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 2) h0
    simp [hP, Polynomial.coeff_X, Polynomial.coeff_C] at this
  have hZ : {ε : K | P.IsRoot ε}.Countable := (Polynomial.finite_setOf_isRoot hP0).countable
  have hD : Dense {ε : K | P.IsRoot ε}ᶜ := hZ.dense_compl K
  have hcι : Continuous ι :=
    ((continuous_id : Continuous fun k : K => k).smul
      (continuous_const : Continuous fun _ : K => (1 : K ⊗[F] E))).congr
      (fun k => (Algebra.algebraMap_eq_smul_one k).symm)
  have hcw : Continuous wε := continuous_const.add (hcι.smul continuous_const)
  have hV : IsOpen (wε ⁻¹' U2) := hU2.preimage hcw
  have h0 : (0 : K) ∈ wε ⁻¹' U2 := by
    change IsUnitNorm K σ (-(gram2R K σ J (w + ι 0 • xb) yb))
    rw [map_zero, zero_smul, add_zero]
    exact h2
  obtain ⟨ε, hεD, hεV⟩ := hD.exists_mem_open hV ⟨0, h0⟩

  set U3 := {v : Fin M → K ⊗[F] E | lam (hR K σ J v v) ≠ 0} with hU3def
  have hU3 : IsOpen U3 := isOpen_ne.preimage
    ((IsModuleTopology.continuous_of_linearMap lam).comp (continuous_hR K σ J continuous_id continuous_id))
  have hO : IsOpen (U1 ∩ U2 ∩ U3) := (hU1.inter hU2).inter hU3
  have hmem : wε ε ∈ U1 ∩ U2 ∩ U3 := by
    refine ⟨⟨?_, hεV⟩, ?_⟩
    · change IsUnitNorm K σ (-(gram2R K σ J xb (wε ε)))
      rw [hg1]
      exact h1
    · change lam (hR K σ J (wε ε) (wε ε)) ≠ 0
      rw [hpoly]
      intro h0
      apply hεD
      change P.IsRoot ε
      simp only [hP, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [← h0]
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (dense_ratVec K hd M).exists_mem_open hO ⟨_, hmem⟩
  refine ⟨z, ?_, ?_, ?_⟩
  · intro h0
    apply hz.2
    change lam (hR K σ J (fun i => inclR K (z i)) (fun i => inclR K (z i))) = 0
    rw [hR_incl, h0, map_zero, map_zero]
  · rw [← hermitianGramDetTwoVectorsTensor_incl]
    exact hz.1.1
  · rw [← hermitianGramDetTwoVectorsTensor_incl]
    exact hz.1.2
end GlobalTheory.PlaneNormApprox
