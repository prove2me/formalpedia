-- Prove2me | Theorems.hex_0e.hex_06.Thm_GlobalTheory_BKReal_exists_N_sub_smul_E_pow_mul
-- name    : GlobalTheory.BKReal.exists_N_sub_smul_E_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:19:08.948014+00:00
-- url     : https://prove2.me/theorems/0e068e55-3bf0-5355-b14a-0ed3327e8bcf
-- title:
--   BKReal: exists N sub smul E pow mul
-- statement:
--   The BKReal construction uses the exists N sub smul E pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowMulDescPochhammerEulerEqEisensteinPow.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowMulDescPochhammerEulerEqEisensteinPow.lean#L22-L35

import Mathlib
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSumMonomialAdd
import Definitions.hex_c8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulDescPochhammerEulerEqEisensteinPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries GlobalTheory.BK GlobalTheory.BKReal
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKReal
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]

theorem GlobalTheory.BKReal.exists_N_sub_smul_E_pow_mul (l e : ℕ) {c : K} (hc : ‖c‖ ≤ 1) {g : K⟦X⟧} (hg : g ∈ A O K)
    (j : ℕ) : ∃ g' ∈ A O K,
      N K (E K l e ^ j * g) - c • (E K l e ^ j * g) = E K l e ^ (j - 1) * g' := by sorry
