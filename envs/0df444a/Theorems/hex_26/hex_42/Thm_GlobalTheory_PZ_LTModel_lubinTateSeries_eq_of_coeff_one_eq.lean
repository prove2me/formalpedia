-- Prove2me | Theorems.hex_26.hex_42.Thm_GlobalTheory_PZ_LTModel_lubinTateSeries_eq_of_coeff_one_eq
-- name    : GlobalTheory.PZ.LTModel.lubinTateSeries_eq_of_coeff_one_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:22:16.205402+00:00
-- url     : https://prove2.me/theorems/26423531-1e77-5092-8db7-344cfa0c3412
-- title:
--   LTModel: lubin Tate Series eq of coeff one eq
-- statement:
--   The LTModel construction uses the lubin Tate Series eq of coeff one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean#L182-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LubinTateSeriesEqOfCoeffOneEq.lean#L182-L236

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PZ.LTModel.lubinTateSeries_eq_of_coeff_one_eq {O : Type} [CommRing O] [IsDomain O] {π : O} (hπ : Irreducible π) {q : ℕ} (hq : 2 ≤ q)
    {φ ψ : PowerSeries O} (h0 : PowerSeries.constantCoeff φ = 0) (h0' : PowerSeries.constantCoeff ψ = 0)
    (h1 : PowerSeries.coeff 1 φ = PowerSeries.coeff 1 ψ)
    (h : PowerSeries.C π * φ + φ ^ q =
      PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries O) φ)
    (h' : PowerSeries.C π * ψ + ψ ^ q =
      PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries O) ψ) : φ = ψ := by sorry
