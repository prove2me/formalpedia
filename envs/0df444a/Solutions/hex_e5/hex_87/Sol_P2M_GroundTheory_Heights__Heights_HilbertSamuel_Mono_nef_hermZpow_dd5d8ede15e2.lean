-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_nef_hermZpow_dd5d8ede15e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:16.774445+00:00
-- url     : https://prove2.me/submissions/b5a0ecb6-6f12-4dbf-9fcc-658d84b80b3f

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Theorems.hex_8f.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_geoNum_one_smul_bb7995c8a11e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
theorem _root_.solution {P : Ideal (MRing ι)} {M : HermLine ι} (h : NefOnFibres P M.a) (a : ℕ) :
    NefOnFibres P (Inter.hermZpow M a).a := by
  intro W h1 h2 h3 h4
  show 0 ≤ geoNum 1 W (fun _ => (a : ℤ) • M.a)
  rw [geoNum_one_smul]
  exact mul_nonneg (Nat.cast_nonneg _) (h W h1 h2 h3 h4)
end GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
