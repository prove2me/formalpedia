-- Prove2me | Theorems.hex_36.hex_e2.Thm_P2M_PI_AmpRootHaarW_rstab_mul__ad1abe808368
-- name    : P2M_PI_AmpRootHaarW_rstab_mul__ad1abe808368
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:31.982534+00:00
-- url     : https://prove2.me/theorems/36e26318-bc0f-5de4-953c-7001d3d32182
-- title:
--   P2 M PI Amp Root Haar W rstab mul  ad1abe808368: P2 M PI Amp Root Haar W rstab mul  ad1abe808368
-- statement:
--   The P2 M PI Amp Root Haar W rstab mul  ad1abe808368 construction uses the P2 M PI Amp Root Haar W rstab mul  ad1abe808368 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean#L47-L53

import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Definitions.hex_4b.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}

theorem P2M_PI_AmpRootHaarW_rstab_mul__ad1abe808368 {g a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r))
    (ha : a ∈ RStab k r g) (hb : b ∈ RStab k r g) : a * b ∈ RStab k r g := by sorry

alias «PI».«AmpRootHaarW».«rstab_mul'» := P2M_PI_AmpRootHaarW_rstab_mul__ad1abe808368
