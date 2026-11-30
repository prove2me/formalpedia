-- Prove2me | Theorems.hex_26.hex_09.Thm_GlobalTheory_teichSelf_double
-- name    : GlobalTheory.teichSelf_double
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:20:10.509719+00:00
-- url     : https://prove2.me/theorems/2609266e-028c-51ad-b2d4-5796f688a418
-- title:
--   Global Theory: teich Self double
-- statement:
--   The Global Theory construction uses the teich Self double property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/HasGaugeAdjointTeichmullerEndSelfConjugatePlace.lean#L203-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/HasGaugeAdjointTeichmullerEndSelfConjugatePlace.lean#L203-L258

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfLadicActionLimitStatement
import Definitions.hex_4e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusLiftEmbeddingsUnitStatement
import Definitions.hex_ca.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndSelfConjugatePlace
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory

theorem GlobalTheory.teichSelf_double : ∀ (C : Type) [Field C] [CharZero C] (V : VF C) (dd d d' : ℕ) (I I' : Fin 2 → Type) (X : RawChart C d I (Fin dd)) (X' : RawChart C d' I' (Fin 2 × Fin dd)), (∀ i, MvPowerSeries.constantCoeff (X.lg i) = 0) → (∀ i, MvPowerSeries.constantCoeff (X.ex i) = 0) → MvPowerSeries.constantCoeff X.h = 0 → (X'.lg = fun x => inCol x.1 (X.lg x.2)) → (X'.ex = fun x => inCol x.1 (X.ex x.2)) → X'.h = ∑ col, hCol col X.h → ∀ M M' : Matrix (Fin dd) (Fin dd) C, IsEnd X V M M' → IsEnd X' V (fun x y => if x.1 = y.1 then M x.2 y.2 else 0) (fun x y => if x.1 = y.1 then M' x.2 y.2 else 0) := by sorry
