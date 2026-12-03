-- Prove2me | solution 1 for Formalism.MainNotions.N.KHf.comp_mem_Lx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:49:37.667742+00:00
-- url     : https://prove2.me/submissions/dfa4b1b6-6daf-448b-ab22-2b84e938a778

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Theorems.hex_cd.hex_59.Thm_Formalism_MainNotions_N_KHf_fLoc_map
import Theorems.hex_23.hex_ab.Thm_Formalism_MainNotions_N_KHf_cob_mem_fZ
import Theorems.hex_c5.hex_13.Thm_Formalism_MainNotions_N_KHf_evalScalar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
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
attribute [local simp] Formalism.NG.epsMap_apply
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
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
namespace Formalism.MainNotions.N.KHf
theorem _root_.solution {P : Type} [AddCommGroup P] [Module R' P] [Module (D.nd.O i) P] [SMulCommClass R' (D.nd.O i) P]
    (hP : ∀ (c : D.nd.O i) (m : P), c • m = (algebraMap (D.nd.O i) R' c) • m) (x' : X') (l : K.Col i dc) :
    letI := evalModO i (R' := R') x'
    haveI := evalTower i (R' := R') x'
    OrbC i dc (repE i dc r χ x' (K.colIdx i dc l)) →
      ∀ (f : P →ₗ[R'] EvalSp (D.nd.O i) d R' x')
        (z : coZ1s (resRep (uRep (D.nd.O i) (M := P) r χ) (Γn i dc (K.colIdx i dc l)))),
        Submodule.mkQ _ z ∈ Hfe₁ i dc r χ (Pe := P) l →
        (fun g : Γn i dc (K.colIdx i dc l) => f ((z : Γn i dc (K.colIdx i dc l) → P) g)) ∈ Lx i dc r χ x' l := by
  letI := evalModO i (R' := R') x'
  haveI := evalTower i (R' := R') x'
  intro hO f z hz
  obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.1 hz
  have hb := (Submodule.Quotient.eq _).1 hyz
  obtain ⟨m, hm⟩ := hb
  let fO : P →ₗ[D.nd.O i] EvalSp (D.nd.O i) d R' x' :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c m => by
        rw [hP, f.map_smul, evalScalar]
        rfl }
  have hfe : ∀ g m, fO (resRep (uRep (D.nd.O i) (M := P) r χ) (Γn i dc (K.colIdx i dc l)) g m) =
      repE i dc r χ x' (K.colIdx i dc l) g (fO m) := fun g m => f.map_smul _ _
  have h1 := fLoc_map i dc _ (repE i dc r χ x' (K.colIdx i dc l)) fO hfe _ hy
  have h2 := cob_mem_fZ i dc _ hO (f m)
  have heq : (fun g : Γn i dc (K.colIdx i dc l) => f ((z : Γn i dc (K.colIdx i dc l) → P) g)) =
      (fun g => fO ((y : Γn i dc (K.colIdx i dc l) → P) g)) -
        (fun g => repE i dc r χ x' (K.colIdx i dc l) g (f m) - f m) := by
    funext g
    have hg : resRep (uRep (D.nd.O i) (M := P) r χ) (Γn i dc (K.colIdx i dc l)) g m - m =
        (y : Γn i dc (K.colIdx i dc l) → P) g - (z : Γn i dc (K.colIdx i dc l) → P) g := congrFun hm g
    have hz' : (z : Γn i dc (K.colIdx i dc l) → P) g = (y : Γn i dc (K.colIdx i dc l) → P) g -
        (resRep (uRep (D.nd.O i) (M := P) r χ) (Γn i dc (K.colIdx i dc l)) g m - m) := by
      rw [hg]
      abel
    simp only [Pi.sub_apply]
    rw [hz', map_sub, map_sub]
    rw [show f (resRep (uRep (D.nd.O i) (M := P) r χ) (Γn i dc (K.colIdx i dc l)) g m) =
      repE i dc r χ x' (K.colIdx i dc l) g (f m) from hfe g m]
    rfl
  show _ ∈ fZ i dc _ _
  rw [heq]
  exact sub_mem h1 h2
end Formalism.MainNotions.N.KHf
