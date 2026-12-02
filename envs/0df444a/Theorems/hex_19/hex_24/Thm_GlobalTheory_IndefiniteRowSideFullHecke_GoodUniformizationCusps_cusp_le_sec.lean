-- Prove2me | Theorems.hex_19.hex_24.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodUniformizationCusps_cusp_le_sec
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GoodUniformizationCusps.cusp_le_sec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:06:56.89115+00:00
-- url     : https://prove2.me/theorems/19241bde-92df-5c80-bffd-4115e14bf88c
-- title:
--   Good Uniformization Cusps: cusp le sec
-- statement:
--   The Good Uniformization Cusps construction uses the cusp le sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/CuspMultiplicationClosed.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/CuspMultiplicationClosed.lean#L37-L38

import Mathlib
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_88.hex_fa.Def_Formalism_LocalToGlobal_ProjectiveLattices_JFDFree
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c6.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspMultiplicationClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodUniformizationCusps
open NumberField Formalism.L2.Pj Formalism.L2.PjFree ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.GoodUniformizationCusps.cusp_le_sec (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hn : Even n) :
    Cusp U a n hn ≤ sec Xo c a n := by sorry
