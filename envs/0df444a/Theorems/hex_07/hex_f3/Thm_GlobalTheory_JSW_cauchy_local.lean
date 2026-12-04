-- Prove2me | Theorems.hex_07.hex_f3.Thm_GlobalTheory_JSW_cauchy_local
-- name    : GlobalTheory.JSW.cauchy_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:56:14.72643+00:00
-- url     : https://prove2.me/theorems/07f39f36-810f-52e2-8081-369fdb70cd64
-- title:
--   JSW: cauchy local
-- statement:
--   The JSW construction uses the cauchy local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MultisetProdMapProductEqProdProd.lean#L14-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MultisetProdMapProductEqProdProd.lean#L14-L40

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_d4.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyIdentitySchurFormalDegreeStatement
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MkSumProdHsymmMulProdOneSubStatement
import Definitions.hex_94.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerInversePowerSeriesEvalOneStatement
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumRegroupAntitonePartitionsByDegreeStatement
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JSW
open Finset

theorem GlobalTheory.JSW.cauchy_local {m n : ℕ} (hmn : m ≤ n) (α : Fin n → ℂ) (β : Fin m → ℂ) (T : ℂ)
    (hs : Summable fun l : {l : Fin m → ℕ // Antitone l} =>
      ‖schurAt (padTo hmn l.1) α * schurAt l.1 β‖ * ‖T‖ ^ (∑ i, l.1 i)) :
    (∀ i j, 1 - α i * β j * T ≠ 0) ∧
    HasSum (fun l : {l : Fin m → ℕ // Antitone l} =>
      schurAt (padTo hmn l.1) α * schurAt l.1 β * T ^ (∑ i, l.1 i))
      (∏ i, ∏ j, (1 - α i * β j * T)⁻¹) := by sorry
