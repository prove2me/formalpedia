-- Prove2me | solution 1 for GlobalTheory.ScalarFrob.subsingleton_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:15:01.932476+00:00
-- url     : https://prove2.me/submissions/a6e376b1-9234-4eae-bc8b-ae4025095ba1

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_94.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalarStatement
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstHalfLocalCohomologyVanishingOfLocalDualityT
import Theorems.hex_de.hex_d4.Thm_GlobalTheory_ScalarFrob_exists_finite_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ScalarFrob
variable {Γ R M : Type} [Group Γ] [TopologicalSpace Γ] [CommRing R] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [DiscreteTopology M]
namespace GlobalTheory.ScalarFrob
theorem _root_.solution [CompactSpace Γ] (rho : Representation R Γ M) (hc : ContAction rho) {l : ℕ} (hl0 : 0 < l)
    (hl : ∀ m : M, ∃ n : ℕ, l ^ n • m = 0)
    (h : ∀ (N : AddSubgroup M) (hN : ∀ g, ∀ m ∈ N, rho g m ∈ N) (n : ℕ) [Module (ZMod (l ^ n)) N] [Finite N], 0 < n →
      Subsingleton (H1 (subRep rho N hN (l ^ n))) ∧ Subsingleton (H2 (subRep rho N hN (l ^ n)))) :
    Subsingleton (H1 rho) ∧ Subsingleton (H2 rho) := by
  constructor
  · rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
    rintro f -
    obtain ⟨N, n, hn, hfin, hS, hN, hk⟩ :=
      exists_finite_stable rho hc hl0 hl (isCompact_range f.2.1).finite_of_discrete
    letI : Module (ZMod (l ^ n)) N := AddCommGroup.zmodModule hk
    have h1 := (h N hN n hn).1
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff] at h1
    obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 (h1 (x := ⟨fun g => ⟨f.1 g, hS ⟨g, rfl⟩⟩, f.2.1.subtype_mk _,
      fun g g' => Subtype.ext (f.2.2 g g')⟩) trivial)
    exact (mem_coboundaries1 _ _).2 ⟨m.1, fun g => congrArg Subtype.val (hm g)⟩
  · rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
    rintro f -
    obtain ⟨N, n, hn, hfin, hS, hN, hk⟩ :=
      exists_finite_stable rho hc hl0 hl (isCompact_range f.2.1).finite_of_discrete
    letI : Module (ZMod (l ^ n)) N := AddCommGroup.zmodModule hk
    have h1 := (h N hN n hn).2
    rw [Submodule.Quotient.subsingleton_iff, eq_top_iff] at h1
    obtain ⟨c, hc', hm⟩ := (separated_dvr_second_cohomology_mem _ _).1 (h1 (x := ⟨fun g => ⟨f.1 g, hS ⟨g, rfl⟩⟩, f.2.1.subtype_mk _,
      fun g g' k => Subtype.ext (f.2.2 g g' k)⟩) trivial)
    exact (separated_dvr_second_cohomology_mem _ _).2 ⟨fun g => (c g).1, continuous_subtype_val.comp hc',
      funext fun p => congrArg Subtype.val (congrFun hm p)⟩
end GlobalTheory.ScalarFrob
