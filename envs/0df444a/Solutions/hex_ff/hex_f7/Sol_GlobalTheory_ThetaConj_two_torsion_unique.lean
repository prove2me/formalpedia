-- Prove2me | solution 1 for GlobalTheory.ThetaConj.two_torsion_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:40:33.590453+00:00
-- url     : https://prove2.me/submissions/29b9aa6c-6a5a-472f-bbb7-22d2df0eb2fb

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslateStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaConj
namespace GlobalTheory.ThetaConj
theorem _root_.solution {Λ : AddSubgroup ℂ} (h : IsLat Λ) (w : ℂ) (k : ℤ)
    (hw : w * (1 - w) = 2 * k) {t t' : ℂ}
    (h2 : 2 * t ∈ Λ) (ha : w * t ∉ Λ) (hb : (1 - w) * t ∉ Λ)
    (h2' : 2 * t' ∈ Λ) (ha' : w * t' ∉ Λ) (hb' : (1 - w) * t' ∉ Λ)
    (hs : ∀ z ∈ Λ, w * z ∈ Λ) : t - t' ∈ Λ := by
  have hk : ∀ u, 2 * u ∈ Λ → w * (1 - w) * u ∈ Λ := by
    intro u hu
    have := Λ.zsmul_mem hu k
    rw [hw]; convert this using 1; rw [zsmul_eq_mul]; ring
  have hs' : ∀ z ∈ Λ, (1 - w) * z ∈ Λ := fun z hz => by
    have := Λ.sub_mem hz (hs z hz); convert this using 1; ring

  have four : ∀ a b u : ℂ, 2 * a ∈ Λ → 2 * b ∈ Λ → 2 * u ∈ Λ → a ∉ Λ → b ∉ Λ → a - b ∉ Λ →
      u ∈ Λ ∨ u - a ∈ Λ ∨ u - b ∈ Λ ∨ u - a - b ∈ Λ := by
    obtain ⟨w₁, w₂, hi, rfl⟩ := h
    intro a b u h1 h2 h3 ha hb hab
    have red : ∀ (x : ℂ) (m n : ℤ), x = m * (w₁ / 2) + n * (w₂ / 2) → m % 2 = 0 → n % 2 = 0 →
        x ∈ AddSubgroup.closure ({w₁, w₂} : Set ℂ) := by
      intro x m n hx hm hn
      obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
      obtain ⟨n', rfl⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
      rw [AddSubgroup.mem_closure_pair]
      refine ⟨m', n', ?_⟩
      rw [hx]; simp only [zsmul_eq_mul]; push_cast; ring
    rw [AddSubgroup.mem_closure_pair] at h1 h2 h3
    obtain ⟨a1, a2, ea⟩ := h1
    obtain ⟨b1, b2, eb⟩ := h2
    obtain ⟨u1, u2, eu⟩ := h3
    simp only [zsmul_eq_mul] at ea eb eu
    have ra := red a a1 a2 (by linear_combination (-1 / 2 : ℂ) * ea)
    have rb := red b b1 b2 (by linear_combination (-1 / 2 : ℂ) * eb)
    have rab := red (a - b) (a1 - b1) (a2 - b2)
      (by push_cast; linear_combination (-1 / 2 : ℂ) * ea + (1 / 2 : ℂ) * eb)
    have r0 := red u u1 u2 (by linear_combination (-1 / 2 : ℂ) * eu)
    have r1 := red (u - a) (u1 - a1) (u2 - a2)
      (by push_cast; linear_combination (-1 / 2 : ℂ) * eu + (1 / 2 : ℂ) * ea)
    have r2 := red (u - b) (u1 - b1) (u2 - b2)
      (by push_cast; linear_combination (-1 / 2 : ℂ) * eu + (1 / 2 : ℂ) * eb)
    have r3 := red (u - a - b) (u1 - a1 - b1) (u2 - a2 - b2)
      (by push_cast; linear_combination (-1 / 2 : ℂ) * eu + (1 / 2 : ℂ) * ea + (1 / 2 : ℂ) * eb)
    have na : ¬ (a1 % 2 = 0 ∧ a2 % 2 = 0) := fun h => ha (ra h.1 h.2)
    have nb : ¬ (b1 % 2 = 0 ∧ b2 % 2 = 0) := fun h => hb (rb h.1 h.2)
    have nab : ¬ ((a1 - b1) % 2 = 0 ∧ (a2 - b2) % 2 = 0) := fun h => hab (rab h.1 h.2)
    have : (u1 % 2 = 0 ∧ u2 % 2 = 0) ∨ ((u1 - a1) % 2 = 0 ∧ (u2 - a2) % 2 = 0) ∨
        ((u1 - b1) % 2 = 0 ∧ (u2 - b2) % 2 = 0) ∨
        ((u1 - a1 - b1) % 2 = 0 ∧ (u2 - a2 - b2) % 2 = 0) := by omega
    rcases this with h | h | h | h
    · exact Or.inl (r0 h.1 h.2)
    · exact Or.inr (Or.inl (r1 h.1 h.2))
    · exact Or.inr (Or.inr (Or.inl (r2 h.1 h.2)))
    · exact Or.inr (Or.inr (Or.inr (r3 h.1 h.2)))
  have hkt := hk t h2
  have hab : w * t - (1 - w) * t ∉ Λ := fun h => ha (by
    have := Λ.add_mem (Λ.add_mem (hs _ h) hkt) hkt
    convert this using 1; ring)
  rcases four (w * t) ((1 - w) * t) t' (by have := hs _ h2; convert this using 1; ring)
    (by have := hs' _ h2; convert this using 1; ring) h2' ha hb hab with h | h | h | h
  · exact absurd (hs _ h) ha'
  · exact absurd (by have := Λ.add_mem (hs' _ h) hkt; convert this using 1; ring) hb'
  · exact absurd (by have := Λ.add_mem (hs _ h) hkt; convert this using 1; ring) ha'
  · have := Λ.neg_mem h; convert this using 1; ring
end GlobalTheory.ThetaConj
