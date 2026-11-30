-- Prove2me | Theorems.hex_41.hex_01.Thm_GlobalTheory_teichSelf_endP_col
-- name    : GlobalTheory.teichSelf_endP_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:49:31.102197+00:00
-- url     : https://prove2.me/theorems/41015592-8805-5bce-b914-170b61446955
-- title:
--   Global Theory: teich Self end P col
-- statement:
--   The Global Theory construction uses the teich Self end P col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/HasGaugeAdjointTeichmullerEndSelfConjugatePlace.lean#L160-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/HasGaugeAdjointTeichmullerEndSelfConjugatePlace.lean#L160-L184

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
open MvPowerSeries
variable {C : Type} [Field C]
variable {d d' dd : ℕ} {I I' : Fin 2 → Type}

theorem GlobalTheory.teichSelf_endP_col [CharZero C] {τ : Type} (X : RawChart C d I (Fin dd)) (X' : RawChart C d' I' (Fin 2 × Fin dd))
    (hlg : ∀ i, constantCoeff (X.lg i) = 0)
    (e1 : X'.lg = fun x => inCol x.1 (X.lg x.2)) (e2 : X'.ex = fun x => inCol x.1 (X.ex x.2))
    (M : Matrix (Fin dd) (Fin dd) C) (a : Fin 2 × Fin dd → MvPowerSeries τ C) (ha : ∀ i, constantCoeff (a i) = 0)
    (x : Fin 2 × Fin dd) :
    endP X' (fun x y => if x.1 = y.1 then M x.2 y.2 else 0) a x = endP X M (fun y => a (x.1, y)) x.2 := by sorry
