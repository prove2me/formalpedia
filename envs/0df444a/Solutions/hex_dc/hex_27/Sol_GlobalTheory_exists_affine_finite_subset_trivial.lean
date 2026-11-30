-- Prove2me | solution 1 for GlobalTheory.exists_affine_finite_subset_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:37:51.03818+00:00
-- url     : https://prove2.me/submissions/5ec3c955-5db8-4ba8-872a-c4862990ea72

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_09.hex_cd.Thm_GlobalTheory_exists_sec_finite_subset_of_isQuasiAffine
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_exists_isGen_of_nonzeroLocus_eq_top
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_97.hex_24.Thm_GlobalTheory_nonzeroLocus_chartSec
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory
variable {X : Scheme.{0}} {L M : LB X}
namespace GlobalTheory
theorem _root_.solution (hM : M.IsLB) {S : Set X} (hS : S.Finite) {W : X.Opens}
    (hW : IsAffineOpen W) (hSW : S ⊆ W) : ∃ V : X.Opens, IsAffineOpen V ∧ S ⊆ V ∧ V ≤ W ∧
      ∃ t : (M.pull V.ι).Gen, t.IsGen := by
  have : IsAffine W := hW
  obtain ⟨s, h₁, -, h₂⟩ := exists_sec_finite_subset_of_isQuasiAffine (LB.isLB_pull hM W.ι)
    (S := W.ι ⁻¹' S) (hS.preimage W.ι.isOpenEmbedding.injective.injOn) (U := ⊤) (Set.subset_univ _)
  have hle : W.ι ''ᵁ nonzeroLocus s ≤ W := W.ι_image_le _
  refine ⟨W.ι ''ᵁ nonzeroLocus s, h₂.image_of_isOpenImmersion _,
    fun x hx => ⟨⟨x, hSW hx⟩, h₁ hx, rfl⟩, hle, ?_⟩
  refine exists_isGen_of_nonzeroLocus_eq_top (chartSec (chartPullSame M
    (fun _ : PUnit => (W.ι ''ᵁ nonzeroLocus s).ι) (fun _ => W.ι) (fun _ => 1) (X.homOfLE hle)
    fun _ => (X.homOfLE_ι hle).symm) s) ?_
  rw [nonzeroLocus_chartSec _ _ fun y _ _ => exists_chart (LB.isLB_pull hM _) y]
  refine top_le_iff.1 fun y _ => ?_
  obtain ⟨z, hz, e⟩ := y.2
  have : X.homOfLE hle y = z := Subtype.ext ((X.homOfLE_apply hle y).trans e.symm)
  exact (this ▸ hz : X.homOfLE hle y ∈ nonzeroLocus s)
end GlobalTheory
