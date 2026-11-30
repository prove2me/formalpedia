-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.flag_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:01:42.080144+00:00
-- url     : https://prove2.me/submissions/50f6981e-a5d3-44cc-89ba-e75b34c909ab

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_57.hex_04.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_flagSets_succ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_40.hex_cc.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_clear
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add
import Theorems.hex_05.hex_e9.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_sub
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
theorem _root_.solution [FiniteDimensional K V] (F : ℤ → Submodule K V) (hF : Antitone F) (lo : ℤ) (N : ℕ)
    (hlo : F lo = ⊤) (hhi : F (lo + N) = ⊥) :
    ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V) (α : Fin (Module.finrank K V) → ℤ),
      (∀ k, lo ≤ α k ∧ α k < lo + N) ∧ (∀ k, b k ∈ F (α k)) ∧
      (∀ a, ∀ y ∈ F a, ∀ k, α k < a → b.coord k y = 0) ∧
      (∀ a, ((Finset.univ.filter fun k => a ≤ α k).card : ℕ) = Module.finrank K (F a)) := by
  set top : ℤ := lo + (N : ℤ) with htop
  let S := flagSets F hF top hhi
  have hmono : ∀ j k, j ≤ k → (S j).s ⊆ (S k).s := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (flagSets_succ F hF top hhi k)
  have hN : top - (N : ℤ) = lo := by rw [htop]; ring
  have hind : LinearIndependent K (fun x : (S N).s => (x : V)) := (S N).ind
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun x : (S N).s => (x : V)) := by
    rw [Subtype.range_coe]
    intro y _
    have : y ∈ F (top - N) := by rw [hN, hlo]; trivial
    exact (S N).spn this
  let B0 : Module.Basis (S N).s K V := Module.Basis.mk hind hsp
  haveI : Finite (S N).s := Module.Finite.finite_basis B0
  haveI : Fintype (S N).s := Fintype.ofFinite _
  have hcard : Fintype.card (S N).s = Module.finrank K V := (Module.finrank_eq_card_basis B0).symm
  let eqv : (S N).s ≃ Fin (Module.finrank K V) := Fintype.equivFinOfCardEq hcard
  let b : Module.Basis (Fin (Module.finrank K V)) K V := B0.reindex eqv
  have hbk : ∀ k, b k = ((eqv.symm k : (S N).s) : V) := fun k => by
    simp [b, B0, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  have hex : ∀ k, ∃ j, ((eqv.symm k : (S N).s) : V) ∈ (S j).s := fun k => ⟨N, (eqv.symm k).2⟩
  let lev : Fin (Module.finrank K V) → ℕ := fun k => Nat.find (hex k)
  have hlev_mem : ∀ k, ((eqv.symm k : (S N).s) : V) ∈ (S (lev k)).s := fun k => Nat.find_spec (hex k)
  have hlev_le : ∀ k j, ((eqv.symm k : (S N).s) : V) ∈ (S j).s → lev k ≤ j :=
    fun k j h => Nat.find_min' (hex k) h
  have hlevN : ∀ k, lev k ≤ N := fun k => hlev_le k N (eqv.symm k).2
  have hlev1 : ∀ k, 1 ≤ lev k := by
    intro k
    by_contra h0
    have h0' : lev k = 0 := by omega
    have := hlev_mem k
    rw [h0'] at this
    exact this
  have hmem_iff : ∀ k j, ((eqv.symm k : (S N).s) : V) ∈ (S j).s ↔ lev k ≤ j := fun k j =>
    ⟨hlev_le k j, fun h => hmono _ _ h (hlev_mem k)⟩
  refine ⟨b, fun k => top - lev k, fun k => ⟨?_, ?_⟩, fun k => ?_, ?_, ?_⟩
  · have := hlevN k; dsimp only; omega
  · have := hlev1 k; dsimp only; omega
  · rw [hbk]; exact (S (lev k)).sub (hlev_mem k)
  · intro a y hy k hk
    dsimp only at hk
    by_cases hatop : top ≤ a
    · have : y = 0 := by
        have h1 : F a ≤ F top := hF hatop
        rw [hhi] at h1
        exact (Submodule.mem_bot K).1 (h1 hy)
      rw [this, map_zero]
    · have hlo' : lo < a := by have := hlevN k; omega
      set j : ℕ := (top - a).toNat with hj
      have hja : top - (j : ℤ) = a := by rw [hj]; omega
      have hyS : y ∈ Submodule.span K (S j).s := by
        have : y ∈ F (top - j) := by rw [hja]; exact hy
        exact (S j).spn this
      have hkj : ¬ lev k ≤ j := by omega
      rw [Module.Basis.coord_apply, Module.Basis.repr_reindex_apply]
      clear hy
      induction hyS using Submodule.span_induction with
      | mem g hg =>
        have hgN : g ∈ (S N).s := hmono j N (by omega) hg
        have : g = B0 ⟨g, hgN⟩ := by simp [B0, Module.Basis.mk_apply]
        rw [this, Module.Basis.repr_self, Finsupp.single_apply, if_neg]
        intro heq
        apply hkj
        rw [← hmem_iff, ← heq]
        exact hg
      | zero => simp
      | add x z _ _ hx hz => simp [hx, hz]
      | smul c x _ hx => simp [hx]
  · intro a
    by_cases halo : a ≤ lo
    · have hFa : F a = ⊤ := top_unique (hlo ▸ hF halo)
      rw [hFa, finrank_top]
      rw [Finset.filter_true_of_mem (fun k _ => by have := hlevN k; dsimp only; omega), Finset.card_univ,
        Fintype.card_fin]
    · by_cases hatop : top ≤ a
      · have hFa : F a = ⊥ := le_bot_iff.1 (hhi ▸ hF hatop)
        rw [hFa, finrank_bot]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _
        have := hlev1 k; dsimp only; omega
      · set j : ℕ := (top - a).toNat with hj
        have hja : top - (j : ℤ) = a := by rw [hj]; omega
        have hjN : j ≤ N := by omega
        have hspan : F a = Submodule.span K (S j).s := by
          apply le_antisymm
          · intro y hy
            have : y ∈ F (top - j) := by rw [hja]; exact hy
            exact (S j).spn this
          · rw [Submodule.span_le]
            intro y hy
            have := (S j).sub hy
            rwa [hja] at this
        haveI : Finite (S j).s := Set.Finite.subset (Set.toFinite _) (hmono j N hjN)
        haveI : Fintype (S j).s := Fintype.ofFinite _
        rw [hspan, finrank_span_set_eq_card (S j).ind]
        have hfilt : (Finset.univ.filter fun k => a ≤ top - (lev k : ℤ)) =
            Finset.univ.filter fun k => ((eqv.symm k : (S N).s) : V) ∈ (S j).s := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]
          omega
        rw [hfilt]
        have hinj : Function.Injective fun k : Fin (Module.finrank K V) => ((eqv.symm k : (S N).s) : V) :=
          fun k k' h => eqv.symm.injective (Subtype.ext h)
        rw [← Finset.card_image_of_injective _ hinj]
        congr 1
        ext g
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hg
          refine ⟨eqv ⟨g, hmono j N hjN hg⟩, ?_, ?_⟩ <;> simp [hg]
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
