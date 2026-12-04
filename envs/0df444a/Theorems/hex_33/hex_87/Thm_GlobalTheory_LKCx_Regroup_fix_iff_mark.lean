-- Prove2me | Theorems.hex_33.hex_87.Thm_GlobalTheory_LKCx_Regroup_fix_iff_mark
-- name    : GlobalTheory.LKCx.Regroup.fix_iff_mark
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:22:33.101403+00:00
-- url     : https://prove2.me/theorems/3387dce7-6a32-5521-83a4-822303362c8c
-- title:
--   Regroup: fix iff mark
-- statement:
--   The Regroup construction uses the fix iff mark property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalTermIntegralExpression.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalTermIntegralExpression.lean#L30-L44

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_86.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelesSelfDual
import Definitions.hex_d7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalTermPointSum
import Definitions.hex_9f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzIsogenyClassPointSumCompMulEquiv
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalTermIntegralExpression
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.Regroup
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKCx.Regroup.fix_iff_mark (G : HTGroup p) (hG : G.a = 1) (v : InfinitePlace G.F) (hv : sigPosH (G.gram_herm v) = 1)
    (P : Pair G) (r : grp G P.β) (hr : (r : G.Cˣ × ℚˣ) = (P.γ, P.c)) :
    (∃ z : Fin G.n → ℂ, 0 < (star z ⬝ᵥ (herm G v P.β *ᵥ z)).re ∧ FixL G v P.β r z) ↔ ∃ μ, P.Mark μ := by sorry
