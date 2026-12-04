-- Prove2me | Theorems.hex_23.hex_79.Thm_GlobalTheory_MetaplecticScalarDeriv_continuous_rhoFun
-- name    : GlobalTheory.MetaplecticScalarDeriv.continuous_rhoFun
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:41:30.203836+00:00
-- url     : https://prove2.me/theorems/2379fb83-0f66-502d-9efa-88bfbb7295dd
-- title:
--   Metaplectic Scalar Deriv: continuous rho Fun
-- statement:
--   The Metaplectic Scalar Deriv construction uses the continuous rho Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzOneParameterGroupFormula.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzOneParameterGroupFormula.lean#L34-L36

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_24.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHasDerivAtZeroOfMapAddMulStatement
import Definitions.hex_01.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoSlopeMetaplecticLiftSchwartzStatement
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzUnitaryIntertwinerScalarStatement
import Definitions.hex_9b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzOneParameterGroupFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.MetaplecticScalarDeriv
open MeasureTheory Filter Topology GlobalTheory.RealWeil

theorem GlobalTheory.MetaplecticScalarDeriv.continuous_rhoFun (l : Type) [Fintype l] (w : l ⊕ l → ℝ) {f : EuclideanSpace ℝ l → ℂ} (hf : Continuous f) :
    Continuous (rhoFun w f) := by sorry
