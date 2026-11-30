-- Prove2me | Theorems.hex_40.hex_24.Thm_PI_AmpRootHaarW_nset_fix
-- name    : PI.AmpRootHaarW.nset_fix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:54:20.176123+00:00
-- url     : https://prove2.me/theorems/40243430-081d-53e0-b896-cfff6552fb1a
-- title:
--   Amp Root Haar W: nset fix
-- statement:
--   The Amp Root Haar W construction uses the nset fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L64-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L64-L88

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}

theorem PI.AmpRootHaarW.nset_fix {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ Nset k r)
    {y : Fin (2 * r + k + 1) → ℂ} (hy : ∀ b : Fin r, y (esI k r b) = 0)
    (i : Fin (2 * r + k + 1)) (hi : r ≤ i.val) : (a *ᵥ y) i = y i := by sorry
