-- Prove2me | solution 1 for Formalism.L2.exists_splitPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:35:03.979348+00:00
-- url     : https://prove2.me/submissions/0f713c7e-4720-4cae-9acb-c4052852d5a9

import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_5d.hex_04.Def_ReciprocityTheory_Automorphisms_InstMainA
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_fa.hex_eb.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverSplit
import Theorems.hex_75.hex_42.Thm_Formalism_L2_fixed_of_cO
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_ac.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_completion_integers_precomplete
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b0.hex_31.Thm_ReciprocityTheory_Aut_adic_valued_algebraMap
import Theorems.hex_12.hex_5b.Thm_ReciprocityTheory_Aut_mem_maxIdeal_iff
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2
variable {D : D7}
local notation "cO" => IsCMField.ringOfIntegersComplexConj D.host.E
local notation "Fp" => maximalRealSubfield D.host.E
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace Formalism.L2
theorem _root_.solution (v : PlE D.host) (x0 : 𝓞 D.host.E) (hx0 : x0 ∈ v.asIdeal) (hc0 : cO x0 ∉ v.asIdeal) :
    ∃ s : SplitPlace D.host.E, s.v = belowE v := by
  classical
  set v₀ := belowE v
  obtain ⟨a, ha⟩ := fixed_of_cO (x := x0 + cO x0) (by rw [map_add, cO_cO, add_comm])
  obtain ⟨b, hb⟩ := fixed_of_cO (x := x0 * cO x0) (by rw [map_mul, cO_cO, mul_comm])
  have hbv : b ∈ v₀.asIdeal := by
    show algebraMap _ _ b ∈ v.asIdeal
    rw [hb]; exact v.asIdeal.mul_mem_right _ hx0
  have hav : a ∉ v₀.asIdeal := by
    intro h
    have h' : algebraMap _ _ a ∈ v.asIdeal := h
    rw [ha] at h'
    exact hc0 (by simpa using v.asIdeal.sub_mem h' hx0)

  haveI : IsAdicComplete (IsLocalRing.maximalIdeal (v₀.adicCompletionIntegers Fp)) (v₀.adicCompletionIntegers Fp) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v₀.adicCompletionIntegers Fp)
    have : IsPrecomplete (IsLocalRing.maximalIdeal (v₀.adicCompletionIntegers Fp)) (v₀.adicCompletionIntegers Fp) :=
      Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.completion_integers_precomplete v₀ hϖ
    exact {}
  set Rv := v₀.adicCompletionIntegers Fp
  let g : Polynomial Rv := Polynomial.X ^ 2 - Polynomial.C (algebraMap (𝓞 Fp) Rv a) * Polynomial.X +
    Polynomial.C (algebraMap (𝓞 Fp) Rv b)
  have hcoe : ∀ z : 𝓞 Fp, ((algebraMap (𝓞 Fp) Rv z : Rv) : v₀.adicCompletion Fp) =
      algebraMap Fp (v₀.adicCompletion Fp) (algebraMap (𝓞 Fp) Fp z) := fun z => rfl
  have hmem : ∀ z : 𝓞 Fp, algebraMap (𝓞 Fp) Rv z ∈ IsLocalRing.maximalIdeal Rv ↔ z ∈ v₀.asIdeal := by
    intro z
    rw [ReciprocityTheory.Aut.mem_maxIdeal_iff, hcoe, ReciprocityTheory.Aut.adic_valued_algebraMap]
    exact v₀.valuation_lt_one_iff_mem (K := Fp) z
  have h1 : g.eval 0 ∈ IsLocalRing.maximalIdeal Rv := by
    simp only [g, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    simpa using (hmem b).2 hbv
  have h2 : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Rv) (g.derivative.eval 0)) := by
    have hd : g.derivative.eval 0 = -algebraMap (𝓞 Fp) Rv a := by
      simp [g]
    rw [hd, map_neg, IsUnit.neg_iff]
    exact (IsLocalRing.notMem_maximalIdeal.1 (fun h => hav ((hmem a).1 h))).map _
  obtain ⟨r, hr, -⟩ := HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal Rv) g (by simp only [g]; monicity!) 0 h1 h2
  have hr' : ((r : v₀.adicCompletion Fp)) ^ 2 - algebraMap Fp (v₀.adicCompletion Fp) (a : Fp) * r +
      algebraMap Fp (v₀.adicCompletion Fp) (b : Fp) = 0 := by
    have := congrArg (fun z : Rv => (z : v₀.adicCompletion Fp)) hr.eq_zero
    simp only [g, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at this
    push_cast at this
    rw [hcoe, hcoe] at this
    exact this

  set x : D.host.E := (x0 : D.host.E)
  have hint : IsIntegral Fp x := Algebra.IsIntegral.isIntegral x
  let gF : Polynomial Fp := Polynomial.X ^ 2 - Polynomial.C (a : Fp) * Polynomial.X + Polynomial.C (b : Fp)
  have hgF_monic : gF.Monic := by simp only [gF]; monicity!
  have hgF_deg : gF.natDegree = 2 := by simp only [gF]; compute_degree!
  have hax : algebraMap Fp D.host.E (a : Fp) = x + IsCMField.complexConj D.host.E x := by
    have e := congrArg (fun z : 𝓞 D.host.E => (z : D.host.E)) ha
    rw [ReciprocityTheory.Aut.split_coe_algebraMap] at e
    rw [e, show ((x0 + cO x0 : 𝓞 D.host.E) : D.host.E) = (x0 : D.host.E) + ((cO x0 : 𝓞 D.host.E) : D.host.E) from rfl,
      IsCMField.coe_ringOfIntegersComplexConj]
  have hbx : algebraMap Fp D.host.E (b : Fp) = x * IsCMField.complexConj D.host.E x := by
    have e := congrArg (fun z : 𝓞 D.host.E => (z : D.host.E)) hb
    rw [ReciprocityTheory.Aut.split_coe_algebraMap] at e
    rw [e, show ((x0 * cO x0 : 𝓞 D.host.E) : D.host.E) = (x0 : D.host.E) * ((cO x0 : 𝓞 D.host.E) : D.host.E) from rfl,
      IsCMField.coe_ringOfIntegersComplexConj]
  have hgx : Polynomial.aeval x gF = 0 := by
    rw [Polynomial.aeval_def]
    simp only [gF, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, hax, hbx]
    ring
  have hnot : x ∉ (algebraMap Fp D.host.E).range := by
    rintro ⟨y, hy⟩
    have hc : IsCMField.complexConj D.host.E x = x := by
      rw [← hy]; exact IsCMField.complexConj_apply_eq_self D.host.E y
    apply hc0
    have : cO x0 = x0 := by
      apply RingOfIntegers.ext
      rw [IsCMField.coe_ringOfIntegersComplexConj]; exact hc
    rw [this]; exact hx0
  have hmin : gF = minpoly Fp x := by
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hgF_monic
      (minpoly.dvd Fp x hgx) ?_)
    rw [hgF_deg]
    have h0 := minpoly.natDegree_pos hint
    have h1' : (minpoly Fp x).natDegree ≠ 1 := fun h => hnot ((minpoly.natDegree_eq_one_iff).1 h)
    omega
  have hroot : Polynomial.aeval ((r : v₀.adicCompletion Fp)) (minpoly Fp x) = 0 := by
    rw [← hmin, Polynomial.aeval_def]
    simp only [gF, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact hr'
  let pb := IntermediateField.adjoin.powerBasis hint
  have hpbroot : Polynomial.aeval ((r : v₀.adicCompletion Fp)) (minpoly Fp pb.gen) = 0 := by
    rw [show pb.gen = IntermediateField.AdjoinSimple.gen Fp x from rfl, IntermediateField.minpoly_gen]
    exact hroot
  have htop : IntermediateField.adjoin Fp {x} = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [IntermediateField.finrank_top', IntermediateField.adjoin.finrank hint, ← hmin, hgF_deg,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  let φ : IntermediateField.adjoin Fp {x} →ₐ[Fp] v₀.adicCompletion Fp := pb.lift _ hpbroot
  let i : D.host.E →ₐ[Fp] v₀.adicCompletion Fp :=
    φ.comp ((IntermediateField.equivOfEq htop.symm).toAlgHom.comp IntermediateField.topEquiv.symm.toAlgHom)
  exact ⟨⟨v₀, i⟩, rfl⟩
end Formalism.L2
