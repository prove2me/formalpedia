-- Prove2me | solution 2 for GlobalTheory.DefiniteOps.opOf_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:53:03.864696+00:00
-- url     : https://prove2.me/submissions/f0ac4bd6-2d33-4706-be77-ce739b4be4c4

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicInnerDoubleCosetOpAdjoint
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeConjPlaceEqDualLabelStatement
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Theorems.hex_bf.hex_29.Thm_GlobalTheory_DefiniteOps_supp_rep
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_6d.hex_5b.Thm_GlobalTheory_IdemSupport_commute_of_suppF
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_1f.hex_4f.Thm_GlobalTheory_SplitHeckeAdj_eq_conj_of_isConjPl
import Theorems.hex_95.hex_06.Thm_GlobalTheory_T_sphericalHeckeCombinations_commute_fixedVectors
import Theorems.hex_a3.hex_c7.Thm_GlobalTheory_T_sphericalHecke_conjPlace_eq_dualLabel
import Theorems.hex_6d.hex_53.Thm_GlobalTheory_T_spherical_label_operators_on_hyperspecial_fixed_vectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteOps
open GlobalTheory.SplitHeckeAdj GlobalTheory.IdemSupport
variable {D : D7}
namespace GlobalTheory.DefiniteOps
theorem _root_.solution {V : HSp D} {M : Type} [AddCommGroup M] [Module ℂ M] (π : GA D V →* Module.End ℂ M) (P P' : Pl D.host.E)
    (c c' : List ℤ →₀ ℂ) (u : M) (hu : ∀ k ∈ hyp V P, π k u = u) :
    opOf π P c (opOf π P' c' u) = opOf π P' c' (opOf π P c u) := by
  obtain ⟨e, f, hP⟩ := (supported_group_and_prime_idempotents V).2.1 P
  obtain ⟨e', f', hP'⟩ := (supported_group_and_prime_idempotents V).2.1 P'
  rcases ((supported_group_and_prime_idempotents V).2.2.1 P e f hP).2.2.2.2 P' e' f' hP' with h | ⟨-, h | h⟩
  · have : Commute (opOf π P c) (opOf π P' c') := by
      refine Commute.sum_left _ _ _ fun d _ => Commute.sum_right _ _ _ fun d' _ => ?_
      refine Commute.smul_left (Commute.smul_right ?_ _) _
      refine Commute.sum_left _ _ _ fun γ hγ => Commute.sum_right _ _ _ fun γ' hγ' => ?_
      exact (commute_of_suppF V h (supp_rep d hP γ hγ) (supp_rep d' hP' γ' hγ')).map π
    exact LinearMap.congr_fun this.eq u
  · rw [h]; exact GlobalTheory.T.sphericalHeckeCombinations_commute_fixedVectors V P c c' M π u hu
  · rw [eq_conj_of_isConjPl h, (GlobalTheory.T.sphericalHecke_conjPlace_eq_dualLabel V P).2.2 c' M π u hu,
      (GlobalTheory.T.sphericalHecke_conjPlace_eq_dualLabel V P).2.2 c' M π _ ((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors V P).2.1 c M π u hu)]
    exact GlobalTheory.T.sphericalHeckeCombinations_commute_fixedVectors V P c _ M π u hu
end GlobalTheory.DefiniteOps
