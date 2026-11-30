-- Prove2me | Theorems.hex_22.hex_44.Thm_GlobalTheory_NL_WDiv_prod_roots
-- name    : GlobalTheory.NL.WDiv.prod_roots
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:58:56.777974+00:00
-- url     : https://prove2.me/theorems/224426c0-a423-46d9-b2d2-3766cc98e097
-- title:
--   WDiv: prod roots
-- statement:
--   The WDiv construction uses the prod roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L81-L86

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv
variable {O : Type} [CommRing O] {L : Type} [Field L] [Algebra O L]

theorem GlobalTheory.NL.WDiv.prod_roots [IsDomain O] {N : ℕ} (hN : 0 < N) {μ : O} (h : IsPrimitiveRoot μ N) :
    ((1 + PowerSeries.X) ^ N - 1 : PowerSeries O) =
      ∏ ν ∈ Polynomial.nthRootsFinset N (1 : O), (1 + PowerSeries.X - PowerSeries.C ν) := by sorry
