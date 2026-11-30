-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_exists_lift_518d3bb1f77b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:00.098132+00:00
-- url     : https://prove2.me/submissions/229b1c60-c682-4312-a138-0cecd27d261c

import Mathlib
import Definitions.hex_72.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsLocFrac
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Theorems.hex_c0.hex_69.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_rs_zero_ee2625e99caf
import Theorems.hex_70.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_seg_ratio_83edc6986f35
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution (hPQ : redIdeal O (mcIdeal O x) ≤ Q) (s : ∀ k, ι k) {b : FractionRing (MRingOver (kap O) ι ⧸ Q)}
    (hb : b ∈ chartRing (kap O) (mseg (genPt (kap O) Q)) s) :
    ∃ a ∈ chartRing O (mseg x) s, a ∈ locAlg x Q ∧ rs x Q a = b := by
  let T : Subalgebra (kap O) (FractionRing (MRingOver (kap O) ι ⧸ Q)) :=
    { carrier := {b | ∃ a ∈ chartRing O (mseg x) s, a ∈ locAlg x Q ∧ rs x Q a = b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, ha', rfl⟩ ⟨b, hb, hb', rfl⟩
        exact ⟨a * b, mul_mem ha hb, mul_mem ha' hb', rs_mul hPQ ha' hb'⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, ha', rfl⟩ ⟨b, hb, hb', rfl⟩
        exact ⟨a + b, add_mem ha hb, add_mem ha' hb', rs_add hPQ ha' hb'⟩
      algebraMap_mem' := by
        intro r
        obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
        exact ⟨algebraMap O Ω c, Subalgebra.algebraMap_mem _ c, Subalgebra.algebraMap_mem _ c,
          rs_algebraMap hPQ c⟩ }
  have h : chartRing (kap O) (mseg (genPt (kap O) Q)) s ≤ T := Algebra.adjoin_le (by
    rintro _ ⟨t, rfl⟩
    by_cases hs : mseg (genPt (kap O) Q) s = 0
    · refine ⟨0, zero_mem _, zero_mem _, ?_⟩
      simp only [hs, div_zero]
      exact rs_zero hPQ
    · obtain ⟨h1, h2⟩ := seg_ratio hPQ hs t
      exact ⟨_, div_mem_chartRing _ _ _, h1, h2⟩)
  exact h hb
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
