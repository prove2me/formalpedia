-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_proof_68354f98e98c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:41:41.510138+00:00
-- url     : https://prove2.me/submissions/43efbff8-5420-4903-9e3a-c8edcc95291e

import Mathlib
import Definitions.hex_52.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartConstantsDetermined
import Definitions.hex_01.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartConstantsDetermined
import Theorems.hex_1a.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_pointOf_mem_c22e4e207d11
import Theorems.hex_b0.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_liesOver_pointOf_2ba59d251bc1
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry NumberField
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartConstantsDetermined
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (F : Type) [Field F] [NumberField F] [Algebra F Ω]
variable {F}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartConstantsDetermined
theorem _root_.solution : Statement := by
  intro K _ ι _ Ω _ F _ _ _ y hU c hc w w' hw
  have hz : pointOf y c w = pointOf y c w' := funext fun p =>
    RingHom.congr_fun hw ⟨y p / y ⟨p.1, c p.1⟩, Algebra.subset_adjoin (Set.mem_range_self p)⟩
  obtain ⟨sg, -, huniq⟩ := hU _ (pointOf_mem y c hc w)
  have e1 := huniq _ (liesOver_pointOf y c w)
  have e2 := huniq (IsFractionRing.lift (K := F) (intsMap_injective w'))
    (by rw [hz]; exact liesOver_pointOf y c w')
  ext x
  rcases x with ⟨_, a, rfl⟩
  show intsMap w a = intsMap w' a
  rw [← IsFractionRing.lift_algebraMap (K := F) (intsMap_injective w) a,
    ← IsFractionRing.lift_algebraMap (K := F) (intsMap_injective w') a, e1, e2]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartConstantsDetermined
