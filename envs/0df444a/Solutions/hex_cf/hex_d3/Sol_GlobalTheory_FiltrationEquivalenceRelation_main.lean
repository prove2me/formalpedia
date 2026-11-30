-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:34:34.000167+00:00
-- url     : https://prove2.me/submissions/5c836b74-7cbf-4309-8939-72d8a8580598

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_86.hex_fd.Thm_GlobalTheory_FiltrationEquivalenceRelation_main_inner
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
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution : ∀ {p q : ℕ} {V : Type} [inst : AddCommGroup V] [inst_1 : Module ℂ V] (act : Formalism.BasicNotions.TH.Mat p q →ₗ[ℂ] Module.End ℂ V), Formalism.BasicNotions.TH.IsLieAct act → ∀ (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ), (∀ (x y : V), Star.star (((ip : V → V →ₗ[ℂ] ℂ) x : V → ℂ) y) = ((ip : V → V →ₗ[ℂ] ℂ) y : V → ℂ) x) → (∀ (x : V), x ≠ (0 : V) → (0 : ℝ) < Complex.re (((ip : V → V →ₗ[ℂ] ℂ) x : V → ℂ) x)) → (∀ (Z : Formalism.BasicNotions.TH.Mat p q) (x y : V), ((ip : V → V →ₗ[ℂ] ℂ) (((act : Formalism.BasicNotions.TH.Mat p q → Module.End ℂ V) Z : V → V) x) : V → ℂ) y = ((ip : V → V →ₗ[ℂ] ℂ) x : V → ℂ) (((act : Formalism.BasicNotions.TH.Mat p q → Module.End ℂ V) (Formalism.BasicNotions.TH.adjZ Z) : V → V) y)) → ∀ {lam : Formalism.BasicNotions.TH.Ix p q → ℚ}, Formalism.BasicNotions.TH.IsParam lam → Formalism.BasicNotions.TH.GapGt lam ((↑(p + q) : ℝ) ^ (3 : ℕ) / (24 : ℝ) + (1 : ℝ)) → Formalism.BasicNotions.TH.GapGt lam ((↑(p + q) : ℝ) - (1 : ℝ)) → ∀ (u : V), (∃ (W : Submodule ℂ V), FiniteDimensional ℂ ↥W ∧ u ∈ W ∧ Formalism.BasicNotions.TH.KStable act W) → u ∈ Formalism.BasicNotions.TH.hwSub act (Formalism.BasicNotions.TH.blattner lam) → (Formalism.BasicNotions.TH.casimir act : V → V) u = (↑(Formalism.BasicNotions.TH.normSq lam - Formalism.BasicNotions.TH.rhoSq (p + q)) : ℂ) • u → (∀ Q ≤ GlobalTheory.FockAlg.genSub act {u}, (∀ (Z : Formalism.BasicNotions.TH.Mat p q), ∀ y ∈ Q, ((act : Formalism.BasicNotions.TH.Mat p q → Module.End ℂ V) Z : V → V) y ∈ Q) → u ∉ Q → Q = ⊥) ∧ ∀ (μ : Formalism.BasicNotions.TH.Ix p q → ℚ), ∃ (S : Submodule ℂ V), FiniteDimensional ℂ ↥S ∧ ∀ x ∈ GlobalTheory.FockAlg.genSub act {u}, x ∈ Formalism.BasicNotions.TH.hwSub act μ → x ∈ S := by
  intro p q V _ _ act hlie ip herm pos hadj lam hl g1 g2 u hfin hu hcas
  let core : InnerProductSpace.Core ℂ V :=
    { inner := fun x y => ip x y
      conj_inner_symm := fun x y => herm y x
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · exact (pos x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra h0
        have := pos x h0
        rw [show ip x x = 0 from hx] at this
        simp at this }
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (cd := core)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore core.toCore
  exact main_inner act hlie hadj hl g1 g2 u hfin hu hcas
end GlobalTheory.FiltrationEquivalenceRelation
