-- Prove2me | Theorems.hex_1d.hex_d5.Thm_GlobalTheory_PMon_Ram_natCast_mem_maximalIdeal_pow_of_ordIs
-- name    : GlobalTheory.PMon.Ram.natCast_mem_maximalIdeal_pow_of_ordIs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:26.205988+00:00
-- url     : https://prove2.me/theorems/1dd5dee9-b951-5e67-ab9c-e5fbbeb2507e
-- title:
--   Ram: nat Cast mem maximal Ideal pow of ord Is
-- statement:
--   The Ram construction uses the nat Cast mem maximal Ideal pow of ord Is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowPrimeMemUnitFiltrationUnitsMin.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowPrimeMemUnitFiltrationUnitsMin.lean#L34-L42

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_23.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowPrimeMemUnitFiltrationUnitsMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.natCast_mem_maximalIdeal_pow_of_ordIs {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {p e : ℕ} (h : OrdIs F p e) : (p : 𝒪[F]) ∈ 𝓂[F] ^ e := by sorry
