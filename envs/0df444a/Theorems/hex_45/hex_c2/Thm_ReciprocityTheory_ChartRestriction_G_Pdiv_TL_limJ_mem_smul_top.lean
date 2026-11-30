-- Prove2me | Theorems.hex_45.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_mem_smul_top
-- name    : ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_mem_smul_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:24:01.99135+00:00
-- url     : https://prove2.me/theorems/45c21c28-5c58-513f-b755-e792592c4715
-- title:
--   TL: lim J mem smul top
-- statement:
--   The TL construction uses the lim J mem smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L212-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L212-L218

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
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
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.TL
variable {O : Type} [CommRing O] (p : ℕ) [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_mem_smul_top (m : ℕ) (a b : O)
    (h : Ideal.Quotient.mk (Ideal.span {(p : O) ^ (m + 1)}) a = Ideal.Quotient.mk _ b) :
    a ≡ b [SMOD (Ideal.span {(p : O)} ^ m • ⊤ : Submodule O O)] := by sorry
