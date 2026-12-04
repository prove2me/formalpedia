-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_proof_5013a92d79b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:43:28.647304+00:00
-- url     : https://prove2.me/submissions/f1b3e358-14e2-47f4-b59a-8f0769125794

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_7f.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_pull_of_top_41a646ee35b6
import Theorems.hex_38.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_pull_iff_b89c57f29891
import Theorems.hex_20.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_pull_comp_28b8d8e69aac
import Theorems.hex_f4.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_of_pull_comp_565e8e528126

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}
namespace GroundTheory.Heights₂.Heights.Model.PullbackBasis
theorem _root_.solution : PullbackBasis.Statement.{u} := by
  intro T Z g M U n s hs
  have h1 := (isBasisOn_pull_iff U.ι M (by rw [Scheme.Opens.opensRange_ι]) s).2 hs
  have h2 := isBasisOn_pull_of_top (g ∣_ U) _ (by rw [Scheme.Opens.ι_preimage_self]) _ h1
  have h3 := isBasisOn_of_pull_comp (g ∣_ U) U.ι M U s h2
  rw [morphismRestrict_ι] at h3
  have h4 := isBasisOn_pull_comp (g ⁻¹ᵁ U).ι g M U s h3
  exact (isBasisOn_pull_iff (g ⁻¹ᵁ U).ι _ (by rw [Scheme.Opens.opensRange_ι]) _).1 h4
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
