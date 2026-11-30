-- Prove2me | Theorems.hex_01.hex_97.Thm_GlobalTheory_Reg_CellChart_basis_over_subalgebra
-- name    : GlobalTheory.Reg.CellChart.basis_over_subalgebra
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:10:53.505948+00:00
-- url     : https://prove2.me/theorems/01978976-e49a-58e8-9604-6a9a00b5e43e
-- title:
--   Cell Chart: basis over subalgebra
-- statement:
--   The Cell Chart construction uses the basis over subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFractionField.lean#L62-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFractionField.lean#L62-L91

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
import Definitions.hex_c7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart

theorem GlobalTheory.Reg.CellChart.basis_over_subalgebra {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (R : Subalgebra K Ω) {n r : ℕ}
    (ix : Fin r ↪ Fin n) (κ : Fin r → Fin n) (P : Matrix (Fin n) (Fin n) R) (N : R) (hN : N ≠ 0)
    (hr : (P.map R.val).rank = r) (hd : ((P.map R.val).submatrix ix κ).det ≠ 0)
    (u : Matrix (Fin n) (Fin r) R) (hu : P * u = N • u) (hc : InCell ix u) (x : Fin n → R)
    (hx : P.mulVec x = N • x) : ∃! a, u.mulVec a = x := by sorry
