-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.GN.adj_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:42:46.344519+00:00
-- url     : https://prove2.me/submissions/3c9aeb27-0e76-4711-b5af-267d30975b5d

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [StarRing E]
namespace PI.UnitaryGroupMassFormula.BetaLUniq.GN
theorem _root_.solution {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    adjugate Z (Fin.last r) (Fin.last r) = det (Z.submatrix Fin.castSucc Fin.castSucc) := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]
end PI.UnitaryGroupMassFormula.BetaLUniq.GN
