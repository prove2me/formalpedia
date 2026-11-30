-- Prove2me | Theorems.hex_20.hex_81.Thm_LateralTheory_DivDb_TanLiePf_DX_X
-- name    : LateralTheory.DivDb.TanLiePf.DX_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:32.420694+00:00
-- url     : https://prove2.me/theorems/2081f441-c1c0-5cd4-b44e-b02a0124c73f
-- title:
--   Tan Lie Pf: DX X
-- statement:
--   The Tan Lie Pf construction uses the DX X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TanLiePf.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TanLiePf.lean#L7-L9

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_eb.hex_ec.Def_Development_EtaleCohomology_DivisorCycles_TanLiePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TanLiePf
open LateralTheory.DivDb

theorem LateralTheory.DivDb.TanLiePf.DX_X {C : Type} [Field C] {N : ℕ} (Y : Mat C N) (p : Fin N × Fin N) :
    DX Y (MvPolynomial.X p) = ∑ k, MvPolynomial.C (Y p.1 k) * MvPolynomial.X (k, p.2) := by sorry
