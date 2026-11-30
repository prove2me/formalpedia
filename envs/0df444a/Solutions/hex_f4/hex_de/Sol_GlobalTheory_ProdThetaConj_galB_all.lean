-- Prove2me | solution 1 for GlobalTheory.ProdThetaConj.galB_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:44:57.938149+00:00
-- url     : https://prove2.me/submissions/e94b4b49-26e7-4a0b-97c0-c0a087134069

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_b3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilPairingGaloisEquivariantCmTorsionStatement
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLatticeStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslateStatement
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmQuadraticPhaseEquivariantEmbeddingsStatement
import Definitions.hex_7d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProduct
import Theorems.hex_87.hex_0a.Thm_GlobalTheory_ProdThetaConj_cj_topHom
import Theorems.hex_2e.hex_b7.Thm_GlobalTheory_ProdThetaConj_exists_conjPair
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ce.hex_dc.Thm_GlobalTheory_ProdThetaConj_ConjPair_const_mul
import Theorems.hex_4b.hex_69.Thm_GlobalTheory_ProdThetaConj_ConjPair_fnConj_eq
import Theorems.hex_92.hex_cd.Thm_GlobalTheory_ProdThetaConj_exists_endo_eq_cj
import Theorems.hex_11.hex_2e.Thm_GlobalTheory_ProdThetaConj_taylor_const_mul
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open GlobalTheory GlobalTheory.ProdThetaConj
namespace GlobalTheory.ProdThetaConj
theorem _root_.solution : ∀ D : D7, galB D := by
  intro D cc δ hc M ρ hK hM N N' r b hb k c t x x' m hm hx ht ⟨u, u', _, hxu, hxu', hu⟩ hG hUG
  set G := comb D (tor0 D cc δ) c t (pullB D (tor0 D cc δ) b (sgStar (lamOf D cc δ))) with hGdef
  let S : Set ℂ := Set.range (fun p : D.what₂.Tau × D.host.E => embT D p.1 p.2) ∪
    Set.range D.host.φ₀ ∪ {g2 (lamOf D cc δ), g3 (lamOf D cc δ), wdPh D (tor0 D cc δ) x} ∪
    Set.range (TaylorLogMetric.taylor D G) ∪ Set.range (TaylorLogMetric.taylor D (U D (tor0 D cc δ) x G)) ∪
    Set.range (TaylorLogMetric.taylor D (Wd D (tor0 D cc δ) x G)) ∪
    Set.range (fun j => wpF (lamOf D cc δ) (u j / ((2 * m : ℕ) : ℂ))) ∪
    Set.range (fun j => wpD (lamOf D cc δ) (u j / ((2 * m : ℕ) : ℂ)))
  have : Countable D.host.E := (Module.finBasis ℚ D.host.E).equivFun.injective.countable
  have hS : S.Countable := by
    simp only [S, Set.countable_union, Set.countable_range, Set.countable_insert,
      Set.countable_singleton, and_self]
  obtain ⟨s, hs⟩ := exists_endo_eq_cj M ρ hS
  have hK' : FixK D ⊤ (topHom s) := fun a =>
    ⟨trivial, by rw [cj_topHom, ← hs _ (by simp [S]) (hK a).1, (hK a).2]⟩
  have hΛ : lamConj M ρ (lamOf D cc δ) = lamConj ⊤ (topHom s) (lamOf D cc δ) := by
    have h2 := (hs (g2 (lamOf D cc δ)) (by simp [S]) hM.2.1).trans (cj_topHom s _).symm
    have h3 := (hs (g3 (lamOf D cc δ)) (by simp [S]) hM.2.2).trans (cj_topHom s _).symm
    simp only [cj] at h2 h3
    simp only [lamConj, h2, h3]
  have hT : torConj D (tor0 D cc δ) M ρ = torConj D (tor0 D cc δ) ⊤ (topHom s) := by
    simp only [torConj, Tor.mk.injEq]
    refine ⟨funext fun τ => funext fun y => ?_, hΛ⟩
    exact (hs (embT D τ y) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      ⟨(τ, y), rfl⟩))))))) (hM.1 τ y)).trans (cj_topHom s _).symm
  have hu' : ∀ j, Adp1 ⊤ (topHom s) (lamOf D cc δ) (2 * m) (u j) (u' j) := fun j => by
    have h := hu j
    change StarPt M ρ (lamOf D cc δ) _ _ at h
    rw [StarPt, hΛ] at h
    refine h.imp id fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, trivial, trivial, ?_, ?_⟩
    · rw [h5, cj_topHom, hs _ (by simp [S]) h3]
    · rw [h6, cj_topHom, hs _ (by simp [S]) h4]
  rw [hT] at hxu' ⊢
  obtain ⟨⟨G', h1, h2⟩, h3⟩ := exists_conjPair hc hK' hb c t u u' hm (hxu ▸ hx) ht hu'
  rw [← hxu, ← hxu'] at h2 h3
  rw [← hGdef] at h1 h2
  rw [h1.fnConj_eq fun α => hs _ (by simp [S]) (hG α)]
  refine ⟨h2.fnConj_eq fun α => hs _ (by simp [S]) (hUG α), fun hw =>
    ⟨(hs _ (by simp [S]) hw).trans h3, ?_⟩⟩
  have h4 := h2.const_mul (wdPh D (tor0 D cc δ) x)
  rw [h3] at h4
  refine h4.fnConj_eq fun α => hs _ ?_ ?_
  · exact Or.inl (Or.inl (Or.inr ⟨α, rfl⟩))
  · rw [taylor_const_mul h2.1]
    exact M.mul_mem hw (hUG α)
end GlobalTheory.ProdThetaConj
