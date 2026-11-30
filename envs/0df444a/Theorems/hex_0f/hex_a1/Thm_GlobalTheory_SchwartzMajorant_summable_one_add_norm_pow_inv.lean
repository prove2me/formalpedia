-- Prove2me | Theorems.hex_0f.hex_a1.Thm_GlobalTheory_SchwartzMajorant_summable_one_add_norm_pow_inv
-- name    : GlobalTheory.SchwartzMajorant.summable_one_add_norm_pow_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:54:09.519384+00:00
-- url     : https://prove2.me/theorems/0fa10b0d-46eb-526a-a994-b6e466ca7113
-- title:
--   Schwartz Majorant: summable one add norm pow inv
-- statement:
--   The Schwartz Majorant construction uses the summable one add norm pow inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSummableMajorantAdelicSchwartzLocallyUnifo.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSummableMajorantAdelicSchwartzLocallyUnifo.lean#L56-L66

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
open GlobalTheory GlobalTheory.SchwartzMajorant
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.SchwartzMajorant.summable_one_add_norm_pow_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] :
    Summable fun z : L => ((1 + ‖z‖) ^ (Module.finrank ℤ L + 1))⁻¹ := by sorry
