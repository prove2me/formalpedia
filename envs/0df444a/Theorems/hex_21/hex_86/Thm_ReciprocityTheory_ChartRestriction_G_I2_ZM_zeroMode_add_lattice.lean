-- Prove2me | Theorems.hex_21.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zeroMode_add_lattice
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ZM.zeroMode_add_lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:00.07566+00:00
-- url     : https://prove2.me/theorems/2186e5fe-d396-50c8-b019-2dc678df5cf8
-- title:
--   ZM: zero Mode add lattice
-- statement:
--   The ZM construction uses the zero Mode add lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ZeroModeAddLattice.lean#L150-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ZeroModeAddLattice.lean#L150-L219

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

theorem ReciprocityTheory.ChartRestriction.G.I2.ZM.zeroMode_add_lattice (hI : IsSplit P I) {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1)
    {x : Vsp X.dim} (hx : x ∈ Col.Ip X I) (v : Vsp X.dim) :
    zmC hI s 0 (v + x) = (X.eps x : ℂ) *
      Complex.exp (Real.pi * Hf (p2 (IR I) v) (p2 (IR I) x) + Real.pi * Hf (p2 (IR I) x) (p2 (IR I) x) / 2) *
        zmC hI s 0 v := by sorry
