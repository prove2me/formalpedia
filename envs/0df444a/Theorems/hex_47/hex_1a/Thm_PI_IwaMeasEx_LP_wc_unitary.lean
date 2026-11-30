-- Prove2me | Theorems.hex_47.hex_1a.Thm_PI_IwaMeasEx_LP_wc_unitary
-- name    : PI.IwaMeasEx.LP.wc_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:54:33.52214+00:00
-- url     : https://prove2.me/theorems/471aa717-e025-530a-b0bb-9f539f2682eb
-- title:
--   LP: wc unitary
-- statement:
--   The LP construction uses the wc unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqOneOfUniLevi.lean#L101-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqOneOfUniLevi.lean#L101-L114

import Definitions.hex_f9.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicDecomposition
import Definitions.hex_13.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqOneOfUniLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.LP
open Matrix Formalism.L2.S.S7.WittLeviSubgroups PI.IwaMeasEx.PD
variable {R : Type} [CommRing R] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n) (lev : ι → ℕ)
  {Fm Fi : Matrix (Fin n) (Fin n) R}

theorem PI.IwaMeasEx.LP.wc_unitary (σ : R →+* R) (Jx : Matrix (Fin n) (Fin n) R) (hFm : Fm * Fi = 1) {W : Matrix ι ι R}
    (hW : (Formalism.UG.cT σ Fm * Jx * Fm).submatrix e e = W) (X : Matrix (Fin n) (Fin n) R)
    (hX : Formalism.UG.cT σ X * Jx * X = Jx) : Formalism.UG.cT σ (wc e Fm Fi X) * W * wc e Fm Fi X = W := by sorry
