-- Prove2me | solution 1 for GlobalTheory.TwistDet.det_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:33:11.474376+00:00
-- url     : https://prove2.me/submissions/903e9fc9-80a7-475f-a96e-582ddb1597ae

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Theorems.hex_41.hex_23.Thm_GlobalTheory_TwistDet_Coord_unique
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_TwistDet_exists_coord
import Theorems.hex_26.hex_ca.Thm_GlobalTheory_TwistDet_Coord_step
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_f2.Thm_GlobalTheory_TwistDet_IsChi_unique
import Theorems.hex_e8.hex_75.Thm_GlobalTheory_TwistDet_IsSub_admissible
import Theorems.hex_b4.hex_1b.Thm_GlobalTheory_TwistDet_IsSub_conjCl
import Theorems.hex_b1.hex_a1.Thm_GlobalTheory_TwistDet_IsSub_erase
import Theorems.hex_28.hex_f0.Thm_GlobalTheory_TwistDet_IsSub_mem_iff
import Theorems.hex_0c.hex_cd.Thm_GlobalTheory_TwistDet_IsSub_unique
import Theorems.hex_98.hex_06.Thm_GlobalTheory_TwistDet_exists_isChi
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_TwistDet_exists_isConjPl
import Theorems.hex_e0.hex_94.Thm_GlobalTheory_TwistDet_ne_of_isSplitPl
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : ℕ} {b : Bool} {n : ℕ}
variable {A : Module.End (X.O i) (Y.Fm i j b)} {bs : Fin n → Y.Fm i j b} {e : Fin n → Y.Dat i j b} {x : X.O i}
open Classical
namespace GlobalTheory.TwistDet
theorem _root_.solution {ch : Set (PlE D.host)} {sg : Bool} (hrel : Rel Y i j b ch sg)
    {Ball : Submodule (X.O i) (Y.Fm i j b)} (hbs : LinearIndependent (X.O i) bs)
    (hAB : Ball.map A ≤ Submodule.span (X.O i) (Set.range bs)) {t : ℕ → PlE D.host → Matrix (Fin n) (Fin n) (X.O i)}
    (ht : ∀ m P, HkIdx i m P → ∀ a, hkO Y i j b m P (bs a) = ∑ c, t m P c a • bs c)
    (hAc : ∀ m P, HkIdx i m P → A ∘ₗ hkO Y i j b m P = hkO Y i j b m P ∘ₗ A) {M : ℕ}
    (hx : ∀ Q, (∀ P ∈ Q, IsSplitPl D.host P) → ClsQ (D := D) Q → Disjoint Q (X.S0 i) → ∀ a,
      Disjoint Q (Y.lev i j b (e a)) → x • Y.thU i j b Q M (e a) ∈ LinearMap.range (Ball.subtype.rTensor _))
    {ι : Type} [Fintype ι] {A₀ : Finset (PlE D.host)} {P : ι → PlE D.host}
    {d : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))} (hd : IsCoord Y i M d)
    (hA : SlopeTestRemainingChoices X i M A₀ P fun q => d (P q)) (hq : placesOver D.host.E D.host.q ⊆ A₀)
    (hd' : placesOver D.host.E D.host.d ⊆ A₀) (hlev : ∀ a, Y.lev i j b (e a) ⊆ A₀)
    {P' : ι → PlE D.host} (hP' : ∀ q, Over (P q) (P' q)) (hch : ∀ q, P' q ∈ ch) {σ : ι → GE N}
    (hσ : ∀ q, IsFrob (N.plOm.1 (P' q)) (normV (P' q)) (σ q)) {k : ℕ} {u : ι → (X.Ok i k)ˣ}
    (hu : ∀ q, u q ^ (X.l i ^ M) = 1) {J₀ : Finset ι} (hJ₀ : ∀ q, q ∉ J₀ → u q = 1) {Q₀ : Finset (PlE D.host)}
    (hQ₀ : IsSub P J₀ Q₀) {χ₀ : Multiplicative (DelQM D.host (X.l i) Q₀ M) →* (X.Ok i k)ˣ} (hχ₀ : IsChi P Q₀ u χ₀)
    {m₀ : Matrix (Fin n) (Fin n) (X.Ok i k)} (hm₀ : Coord A bs e x Q₀ M k χ₀ m₀) (J : Finset ι) :
    Disjoint J J₀ → ∀ (Q : Finset (PlE D.host)) (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ)
      (m : Matrix (Fin n) (Fin n) (X.Ok i k)), IsSub P (J ∪ J₀) Q → IsChi P Q u χ → Coord A bs e x Q M k χ m →
      m.det = (∏ q ∈ J, (polyMat D.R.r (fun m => hcoef i (P' q) m • t m (P' q)) (algebraMap _ (X.Ok i k))
        ((sgnProd sg u fun q' => Multiplicative.toAdd (d (P q') (σ q)) : (X.Ok i k)ˣ) : X.Ok i k)).det) * m₀.det := by
  have : NeZero (X.l i ^ M) := ⟨pow_ne_zero _ (X.lPrime i).out.ne_zero⟩
  induction J using Finset.induction_on with
  | empty =>
    intro _ Q χ m hQ hχ hm
    rw [Finset.empty_union] at hQ
    obtain rfl := hQ.unique hQ₀
    obtain rfl := hχ.unique hχ₀
    rw [hm.unique hbs hm₀, Finset.prod_empty, one_mul]
  | insert q J hqJ ih =>
    intro hdis Q χ m hQ hχ hm
    rw [Finset.disjoint_insert_left] at hdis
    rw [Finset.insert_union] at hQ
    have hq' : q ∉ J ∪ J₀ := by simp [hqJ, hdis.1]
    obtain ⟨Pb, hPb⟩ := exists_isConjPl (P' q)
    have hQ' := hQ.erase hq' hA.2.1 (hP' q) hPb
    obtain ⟨a1, a2, a3, a4⟩ := hQ.admissible Y hd hA hq hd'
    obtain ⟨b1, b2, b3, -⟩ := hQ'.admissible Y hd hA hq hd'
    have hm1 : P' q ∈ Q := (hQ _).2 ⟨q, Finset.mem_insert_self _ _, hP' q⟩
    obtain ⟨χ', hχ'⟩ := exists_isChi P ((Q.erase (P' q)).erase Pb) u hu
    obtain ⟨mp, hmp⟩ := exists_coord (A := A) (e := e) (x := x) hAB P ((Q.erase (P' q)).erase Pb) M
      fun a => hx _ b1.1 b2 b1.2.1 a (b3.mono_right (hlev a))
    have hm' := hmp k u χ' hχ'
    have hidx : ∀ m ∈ Finset.Icc 1 D.R.r, HkIdx i m (P' q) := fun m hm =>
      ⟨(Finset.mem_Icc.1 hm).1, (Finset.mem_Icc.1 hm).2, a1.1 _ hm1, Finset.disjoint_left.1 a1.2.1 hm1⟩
    have hcomp : ∀ x : DelQM D.host (X.l i) Q M, χ (Multiplicative.ofAdd x) = χ' (Multiplicative.ofAdd fun v =>
        x ⟨v.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase v.2)⟩) := by
      intro x
      rw [hχ, hχ']
      refine Finset.prod_congr rfl fun q' _ => ?_
      by_cases h1 : P q' ∈ (Q.erase (P' q)).erase Pb
      · rw [dif_pos h1, dif_pos (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))]
      · rw [dif_neg h1, hJ₀ q' fun h => h1 ((hQ'.mem_iff hA.2.1 q').2 (Finset.mem_union_right _ h))]
        simp
    have hy : psiAt sg χ' (Y.delU i ((Q.erase (P' q)).erase Pb) M (σ q)) =
        sgnProd sg u fun q' => Multiplicative.toAdd (d (P q') (σ q)) := by
      have : χ' (Y.delU i ((Q.erase (P' q)).erase Pb) M (σ q)) =
          ∏ q', u q' ^ (Multiplicative.toAdd (d (P q') (σ q))).val := by
        refine (hχ' (Multiplicative.toAdd _)).trans (Finset.prod_congr rfl fun q' _ => ?_)
        by_cases h1 : P q' ∈ (Q.erase (P' q)).erase Pb
        · rw [dif_pos h1, ← hd _ hQ'.conjCl _ h1]
          rfl
        · rw [dif_neg h1, hJ₀ q' fun h => h1 ((hQ'.mem_iff hA.2.1 q').2 (Finset.mem_union_right _ h)), one_pow]
      cases sg <;> simp [psiAt, sgnProd, this]
    have hstep := Coord.step (fun m hm => ht m _ (hidx m hm)) (fun m hm => hAc m _ (hidx m hm))
      (fun a => hrel M d Q (e a) hd a1 a2 (a3.mono_right (hlev a)) a4 (P' q) Pb hm1 (hQ.conjCl _ hm1 _ hPb)
        (ne_of_isSplitPl (a1.1 _ hm1) hPb) hPb (hch q) k χ χ' hcomp (σ q) (hσ q)) hm'
    rw [hm.unique hbs hstep, Matrix.det_mul, ih hdis.2 _ χ' _ hQ' hχ' hm', Finset.prod_insert hqJ, hy, mul_assoc]
end GlobalTheory.TwistDet
