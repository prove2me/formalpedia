-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.weight_type_of_isotypic_projections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:55.753332+00:00
-- url     : https://prove2.me/submissions/c05420e5-0f3e-43ac-9aa0-899d4082ae39

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
import Theorems.hex_d1.hex_e9.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projection_commutes_monoid
import Theorems.hex_fe.hex_c1.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projection_of_sum
import Theorems.hex_f8.hex_2e.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_generated_eq_enveloping
import Theorems.hex_26.hex_39.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_isotypic_span_top
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] [CharZero R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [NeZero n] (hCR : StableSubspaceCompleteReducibility) (hHW : HighestWeightModuleWeightBounds) (hRel : PolynomialOperatorsGLRelations) (hWt : MonomialsAreWeightVectors) (hFin : PolynomialLocallyFinite)
    (hDP : DividedPowerFormulaCharZero) (hBin : BinomialFormulaCharZero)
    (e : (Fin n → ℤ) → Module.End R (MvPolynomial (ι × Fin n) R))
    (he : ∀ mu, IsIsoProj (glOps R n LL S) mu (e mu)) (G : MvPolynomial (ι × Fin n) R)
    (cond : (Fin n → ℤ) → Prop)
    (hmono : ∀ mu ν : Fin n → ℤ, cond mu → mu (lastIdx n) ≤ ν (lastIdx n) → ν 0 ≤ mu 0 → cond ν)
    (h : ∀ mu, e mu G ≠ 0 → cond mu) : ∀ ν ∈ polWts LL S (polGenSub R LL S G), cond ν := by
  rw [polynomial_generated_eq_enveloping LL S hDP hBin]
  rintro ν ⟨x, hx, hx0, hxν⟩
  have htop := polynomial_isotypic_span_top (R := R) LL (n := n) S hCR hRel hWt hFin
  have hxt : x ∈ ⨆ mu, isoSub (glOps R n LL S) mu := by rw [htop]; exact Submodule.mem_top
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hxt
  have hfe : ∀ mu, e mu x = f mu := fun mu => by
    rw [← hsum]
    exact isotypic_projection_of_sum _ e he f hf mu

  have hker : ∀ mu, e mu G = 0 → e mu x = 0 := by
    intro mu h0
    have hle : generatedSubmodule (glOps R n LL S) G ≤ LinearMap.ker (e mu) := by
      rw [generatedSubmodule, Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      change e mu (u G) = 0
      rw [isotypic_projection_commutes_monoid _ htop e he mu hu, h0, map_zero]
    exact hle hx
  have hiso : ∀ mu, cond mu → isoSub (glOps R n LL S) mu ≤
      MvPolynomial.restrictSupport R {m | cond (wtS LL S m)} := by
    intro mu hmu
    rw [isoSub, Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have h1 := hHW R _ n (glOps R n LL S) (hRel R ι LL n S) mu v hv u hu
    refine (iSup₂_le fun ν' hν' => ?_ : (⨆ ν' ∈ {ν' : Fin n → ℤ | mu (lastIdx n) ≤ ν' (lastIdx n) ∧ ν' 0 ≤ mu 0},
      weightSp (glOps R n LL S) ν') ≤ _) h1
    intro y hy
    rw [MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    have := (hWt R ι LL n S).2 ν' y hy m (by simpa using hm)
    change cond (wtS LL S m)
    rw [this]
    exact hmono mu ν' hmu hν'.1 hν'.2
  have hxZ : x ∈ MvPolynomial.restrictSupport R {m | cond (wtS LL S m)} := by
    rw [← hsum]
    refine Submodule.sum_mem _ fun mu hmu => ?_
    have hne : f mu ≠ 0 := Finsupp.mem_support_iff.1 hmu
    have hG : e mu G ≠ 0 := fun h0 => hne (by rw [← hfe mu]; exact hker mu h0)
    exact hiso mu (h mu hG) (hf mu)
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hx0
  have h2 := (MvPolynomial.mem_restrictSupport_iff R).1 hxZ (by simpa using hm : m ∈ (x.support : Set _))
  have h3 : cond (wtS LL S m) := h2
  rwa [hxν m hm] at h3
end Formalism.MainNotions.G.GLWeightTheory
