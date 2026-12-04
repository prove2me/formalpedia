-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.CoefMemLoc.det_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:41:28.973675+00:00
-- url     : https://prove2.me/submissions/87eb585c-04e4-4dcd-82ab-2e591b8d961d

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_3f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLift
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDerivationExt
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_2d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinorGroupMul
import Definitions.hex_52.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrame
import Definitions.hex_a5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenRsLe
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal GlobalTheory.CompanionTheory.ConeLocal.CoefMemLoc
namespace GlobalTheory.CompanionTheory.ConeLocal.CoefMemLoc
theorem _root_.solution {R : Type} [CommRing R] {m d : ℕ} (I L : Idx m d) :
    (Matrix.of fun k l => if I.1 k = L.1 l then (1 : R) else 0).det = if I = L then 1 else 0 := by
  by_cases h : I = L
  · subst h
    rw [if_pos rfl]
    have e : (Matrix.of fun k l => if I.1 k = I.1 l then (1 : R) else 0) = 1 := by
      ext k l
      simp [Matrix.one_apply, I.2.injective.eq_iff]
    rw [e, Matrix.det_one]
  · rw [if_neg h]
    have hk : ∃ k, ∀ l, I.1 k ≠ L.1 l := by
      by_contra hc
      push_neg at hc
      apply h
      have hsub : Finset.univ.image I.1 ⊆ Finset.univ.image L.1 := by
        intro x hx
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨l, hl⟩ := hc k
        exact Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl.symm⟩
      have hcard : (Finset.univ.image L.1).card ≤ (Finset.univ.image I.1).card := by
        rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_image_of_injective _ L.2.injective]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hr : Set.range I.1 = Set.range L.1 := by
        have := congrArg (fun S : Finset (Fin d) => (S : Set (Fin d))) heq
        simpa using this
      exact Subtype.ext ((StrictMono.range_inj I.2 L.2).1 hr)
    obtain ⟨k, hk⟩ := hk
    exact Matrix.det_eq_zero_of_row_eq_zero k fun l => by simp [hk l]
end GlobalTheory.CompanionTheory.ConeLocal.CoefMemLoc
