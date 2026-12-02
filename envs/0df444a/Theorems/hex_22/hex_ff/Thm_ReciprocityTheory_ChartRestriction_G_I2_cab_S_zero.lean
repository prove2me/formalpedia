-- Prove2me | Theorems.hex_22.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_S_zero
-- name    : ReciprocityTheory.ChartRestriction.G.I2.cab_S_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:28:24.463542+00:00
-- url     : https://prove2.me/theorems/22ffc8f2-0723-5c9e-b2d7-4a8a42412e73
-- title:
--   I2: cab S zero
-- statement:
--   The I2 construction uses the cab S zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ColAbelC.lean#L47-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ColAbelC.lean#L47-L98

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {X : PT E}

theorem ReciprocityTheory.ChartRestriction.G.I2.cab_S_zero (K : Submodule ℝ (Vsp X.dim)) (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
    (hst : ∀ (α : 𝓞 E) a, a ∈ K → act α a ∈ K) (σ : E →+* ℂ) (v : Vsp X.dim) (hv : InPart σ v) :
    Col.S K v = 0 := by sorry
