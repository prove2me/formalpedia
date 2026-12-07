-- Prove2me | solution 2 for GlobalTheory.CutCore.exists_fin_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:35:26.844071+00:00
-- url     : https://prove2.me/submissions/7b4530ee-89df-4ed1-ac53-4429eeac15bd

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenUnitQuotientPrimePowEqExponent
import Definitions.hex_76.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthGlobalCocyclesLeSumPlacesOverStatement
import Definitions.hex_cc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientCocycleSpanRhoCharLeCocyclesStatement
import Definitions.hex_19.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminantStatement
import Definitions.hex_5c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLeStatement
import Definitions.hex_82.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalisedGlobalCocyclesInLocalSpanStatement
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthEqInfKerAddMap
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCocyclesCharBlockOtherTypePrimeStatement
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthInertiaRestrictionCocyclesLeStatement
import Definitions.hex_fe.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeShaStatement
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexDvdClassNumber
import Definitions.hex_8c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCocyclesLeCoboundariesAddSelmerStatement
import Definitions.hex_f7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalSelmer
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthQuotEqZeroIff
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_CutCore_length_mono
import Theorems.hex_92.hex_24.Thm_GlobalTheory_CutCore_length_quot_eq_zero_iff
import Theorems.hex_6a.hex_6e.Thm_GlobalTheory_CutCore_resIne_eq_bot_of_le
import Theorems.hex_89.hex_4a.Thm_P2M_GlobalTheory_CutCore_inR__one_42ebd215a00a
import Theorems.hex_e2.hex_94.Thm_GlobalTheory_BlockDetPoly_main
import Theorems.hex_3d.hex_96.Thm_GlobalTheory_BlockDet_main
import Theorems.hex_9f.hex_7a.Thm_GlobalTheory_CutDet_main
import Theorems.hex_a9.hex_91.Thm_GlobalTheory_CutTrivIne_main
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_Cut_Cob_main
import Theorems.hex_54.hex_05.Thm_GlobalTheory_Cut_Coc_main
import Theorems.hex_1d.hex_e2.Thm_GlobalTheory_Cut_CountL_main
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_Cut_LocCoc_main
import Theorems.hex_3a.hex_2c.Thm_GlobalTheory_Cut_Peel_main
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_Cut_PolyInertia_main
import Theorems.hex_e5.hex_24.Thm_GlobalTheory_Cut_Quad_main
import Theorems.hex_35.hex_ba.Thm_GlobalTheory_Cut_ResidualSelmer_main
import Theorems.hex_1c.hex_57.Thm_GlobalTheory_Cut_SelClass_main
import Theorems.hex_d4.hex_97.Thm_GlobalTheory_Cut_ShaBound_main
import Theorems.hex_8d.hex_1b.Thm_GlobalTheory_CycUnram_main
import Theorems.hex_4e.hex_e8.Thm_GlobalTheory_LenUnitPow_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_a6.hex_76.Thm_GlobalTheory_Proof_LocalGlobalSelmer_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_ea.hex_15.Thm_GlobalTheory_T_inertiaCocycles_charBlock_otherTypePrime
import Theorems.hex_1c.hex_a3.Thm_GlobalTheory_T_length_global_cocycles_le_sum_places_over
import Theorems.hex_a4.hex_0d.Thm_GlobalTheory_T_length_inertia_restriction_cocycles_le
import Theorems.hex_3e.hex_8c.Thm_GlobalTheory_T_localised_global_cocycles_in_local_span
import Theorems.hex_93.hex_a2.Thm_GlobalTheory_WildAdditive_main
import Theorems.hex_a2.hex_fd.Thm_P2M_GlobalTheory_Cut_Check_inR__one_98dd679c7b8e
import Theorems.hex_d7.hex_ef.Thm_P2M_GlobalTheory_Cut_LocCoc_inR__one_263fbb61c692


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.CutCore
variable {D : D7} (i : D.nd.Loc)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (Xs : Set (D.nd.X i))
  (S : IdempotentChoiceData D.nd i)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.CutCore
theorem _root_.solution (eχ : ℕ) (hr : GoodR D.nd i r) (hS : GoodCongruenceObjects D.nd r ρ π S) (hπ : π ∈ Xs)
    (hU : UnrOut i r Xs)
    (hSv : ∀ v ∈ D.nd.S i, (QuadAt i r Xs v ∧ IsUnit (D.nd.zeta i v - 1)) ∨ PolyAt i r Xs π v)
    (hQ : ∀ v ∈ D.nd.Q i, QuadAt i r Xs v) (c : Fin D.R.t)
    (hL : ∀ w (hw : w ∈ placesOver D.host.E (D.nd.l i)),
      LocBound i w hw r Xs (chiRatO D.nd i ((c : ℕ) + 1)) eχ) :
    ∃ C : Submodule (D.nd.O i) (GE D.nd → KOG (D.nd.O i) 1), C ≤ cocChi i r S Xs c ∧
      (∀ f ∈ C, IsFinL i (chiRatO D.nd i ((c : ℕ) + 1)) f) ∧
      (∀ v, v ∉ placesOver D.host.E (D.nd.l i) → resIne i C v = ⊥) ∧
      Module.length (D.nd.O i) ↥(cocChi i r S Xs c) ≤
        (((placesOver D.host.E (D.nd.l i)).ncard * eχ : ℕ) : ℕ∞) * lenQ i ((D.nd.l i : ℕ) : D.nd.O i) +
          (Module.length (D.nd.O i) ↥C + ∑ q ∈ D.nd.Q i, lenQ i (D.nd.zeta i q - 1)) := by
  obtain ⟨C, hC, hfin, hlen⟩ := GlobalTheory.T.length_global_cocycles_le_sum_places_over D i r Xs _ (chiRatO D.nd i ((c : ℕ) + 1)) (cocChi i r S Xs c) eχ
    (fun w hw => ⟨hL w hw, (GlobalTheory.T.localised_global_cocycles_in_local_span D i r ρ π Xs S hr hS hπ w hw).2 c⟩)
  obtain ⟨C', hC', hq, hlen'⟩ := GlobalTheory.Cut.Peel.main D i 1 C (D.nd.Q i)
  refine ⟨C', hC'.trans hC, fun f hf => hfin f (hC' hf), ?_, hlen.trans (add_le_add le_rfl
    (hlen'.trans (add_le_add le_rfl (Finset.sum_le_sum fun q hq' => ?_))))⟩
  · intro v h1
    by_cases h3 : v ∈ D.nd.Q i
    · exact hq v h3
    refine resIne_eq_bot_of_le i (hC'.trans hC) ?_
    by_cases h2 : v ∈ D.nd.S i
    · rcases hSv v h2 with ⟨hqd, hu⟩ | hp
      · have h := GlobalTheory.T.length_inertia_restriction_cocycles_le D i r ρ π Xs S hr hS hπ v (Or.inl h2) hqd c
        rw [lenQ, length_quot_eq_zero_iff.mpr hu, nonpos_iff_eq_zero, Module.length_eq_zero_iff] at h
        exact Submodule.subsingleton_iff_eq_bot.mp h
      · exact GlobalTheory.T.inertiaCocycles_charBlock_otherTypePrime D i r ρ π Xs S hr hS hπ v h2 hp c
    · exact GlobalTheory.Proof.LocalGlobalSelmer.main D i r Xs S _ _ (inR'_one i r S) hU v h1 h2 h3
  · exact (length_mono (Submodule.map_mono hC)).trans
      (GlobalTheory.T.length_inertia_restriction_cocycles_le D i r ρ π Xs S hr hS hπ q (Or.inr hq') (hQ q hq') c)
end GlobalTheory.CutCore
