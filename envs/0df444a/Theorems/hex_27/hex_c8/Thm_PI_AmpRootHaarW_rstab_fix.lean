-- Prove2me | Theorems.hex_27.hex_c8.Thm_PI_AmpRootHaarW_rstab_fix
-- name    : PI.AmpRootHaarW.rstab_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:20.260132+00:00
-- url     : https://prove2.me/theorems/27c88117-6030-56d2-ba14-f0a472c7f74c
-- title:
--   Amp Root Haar W: rstab fix
-- statement:
--   The Amp Root Haar W construction uses the rstab fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L162-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L162-L175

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

theorem PI.AmpRootHaarW.rstab_fix {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    {g a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r)) {p : Point ℂ (r + 1)}
    (hP : ZhatO k r z z' g = ptMat p) (ha : a ∈ RStab k r g) {v : Fin (2 * r + k + 1) → ℂ}
    (h1 : ∀ b : Fin r, v (esI k r b) = 0) (h2 : ∀ b : Fin r, (g⁻¹ *ᵥ v) (esI k r b) = 0) : a *ᵥ v = v := by sorry
