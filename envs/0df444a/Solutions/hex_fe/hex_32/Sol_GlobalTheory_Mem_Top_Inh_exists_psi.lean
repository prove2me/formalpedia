-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Inh.exists_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:30:40.180869+00:00
-- url     : https://prove2.me/submissions/56ee278b-43ec-49d0-86b6-ad2096bf2aea

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_8d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueCharPow
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesOfCh
import Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRichSmall
import Definitions.hex_ac.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBaseOfRich
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Definitions.hex_a6.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsBaseJointFld
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f3.hex_58.Thm_Formalism_HC_D7_exists_prime_mem
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_e1.Thm_Formalism_L2_Host_isClsF_one
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_f2.hex_a1.Thm_GlobalTheory_Mem_PsiExist_psi_exists
import Theorems.hex_71.hex_d4.Thm_GlobalTheory_Mem_Top_finite_offSet
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Inh
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
namespace GlobalTheory.Mem.Top.Inh
theorem _root_.solution (P : Pre) (l : ℕ) (hl : l.Prime) (A : Finset ℕ) :
    ∃ (Q : Finset (HeightOneSpectrum (𝓞 P.host.E))) (k : ℕ) (ψ : HChar P.host.E), IsPsi (H := P.host) l Q ψ ∧ ψ.OrderDvd (l ^ k) ∧
      Chr.IsTwist P.host (offSet P) ψ ∧ (∀ v ∈ Q, ((l : ℕ) : 𝓞 P.host.E) ∉ v.asIdeal) ∧ (∀ v ∈ Q, Ideal.absNorm v.asIdeal ∉ A) ∧
      ψ ≠ 1 := by
  classical
  obtain ⟨Q, ψ, hQ, hψ, hs, hT⟩ := GlobalTheory.Mem.PsiExist.psi_exists P.R P.host l hl
    ((insert l ((finite_offSet P).toFinset ∪ A)).erase 0) (Finset.notMem_erase _ _)
  obtain ⟨a, ha⟩ := hψ.ord
  have key : ∀ v ∈ Q, (Ideal.absNorm v.asIdeal).Prime ∧ ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 P.host.E) ∉ v.asIdeal ^ 2 ∧
      Ideal.absNorm v.asIdeal ∉ (finite_offSet P).toFinset ∪ A := fun v hv => by
    obtain ⟨p, hp, hpv⟩ := Examples₂.PlacesToy.exists_prime_mem v
    obtain ⟨h1, h2⟩ := hs v hv p hp hpv v hpv
    exact ⟨h1 ▸ hp, h1 ▸ h2, h1 ▸ fun hm => hT v hv p (Finset.mem_erase.2 ⟨hp.ne_zero, Finset.mem_insert_of_mem hm⟩) hpv⟩
  refine ⟨Q, a, ψ, hψ, ha, ⟨⟨_, pow_pos hl.pos a, ha⟩, hψ.triv, hψ.tame, fun v hv => ?_⟩,
    fun v hv => hT v hv l (Finset.mem_erase.2 ⟨hl.ne_zero, Finset.mem_insert_self _ _⟩),
    fun v hv h => (key v hv).2.2 (Finset.mem_union_right _ h), fun h => ?_⟩
  · have hv' : v ∈ Q := by_contra fun h => hv ((hψ.ram v).2 h)
    exact ⟨hψ.split v hv', (key v hv').1, (key v hv').2.1,
      fun hm => (key v hv').2.2 (Finset.mem_union_left _ ((finite_offSet _).mem_toFinset.2 hm))⟩
  · obtain ⟨v, hv⟩ := hQ
    exact ((hψ.ram v).1 (h ▸ isClsF_one.unr v)) hv
end GlobalTheory.Mem.Top.Inh
