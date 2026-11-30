-- Prove2me | solution 1 for GroundTheory.LocalField.psEval_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:35:06.850178+00:00
-- url     : https://prove2.me/submissions/596df2bc-37bf-4050-a40a-4e559ff659a0

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Theorems.hex_54.hex_a0.Thm_GroundTheory_LocalField_psTerm_add
import Theorems.hex_26.hex_35.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution {σ : Type*} [Finite σ] (f g : MvPowerSeries σ 𝒪[K]) {x : σ → Ω}
    (hx : ∀ i, valuation Ω (x i) < 1) :
    psEval (f + g) x = psEval f x + psEval g x := by
  have := t2Space_of_isValuativeTopology Ω
  have h := (hasSum_psEval' f x hx).add (hasSum_psEval' g x hx)
  exact (hasSum_psEval' (f + g) x hx).unique (by rw [psTerm_add]; exact h)
end GroundTheory.LocalField
