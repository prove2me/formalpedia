-- Prove2me | Theorems.hex_0d.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_sum_im_coord_mul
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ZM.sum_im_coord_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:59:00.076151+00:00
-- url     : https://prove2.me/theorems/0d495d9d-977c-5500-b9e9-baec5eaa4ae6
-- title:
--   ZM: sum im coord mul
-- statement:
--   The ZM construction uses the sum im coord mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ZeroModeAddLattice.lean#L57-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ZeroModeAddLattice.lean#L57-L76

import Definitions.hex_c7.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealSpan
import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}

theorem ReciprocityTheory.ChartRestriction.G.I2.ZM.sum_im_coord_mul (hI : IsSplit P I) (γ : Vsp X.dim) {b : Vsp X.dim} (hb : b ∈ IR I) :
    ∑ k, ((z (IR I) k γ).im : ℂ) * z (IR I) k b = ((Hf γ b).im : ℂ) := by sorry
