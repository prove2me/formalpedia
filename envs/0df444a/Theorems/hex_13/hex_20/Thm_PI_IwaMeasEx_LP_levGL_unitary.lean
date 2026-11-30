-- Prove2me | Theorems.hex_13.hex_20.Thm_PI_IwaMeasEx_LP_levGL_unitary
-- name    : PI.IwaMeasEx.LP.levGL_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:31.103208+00:00
-- url     : https://prove2.me/theorems/1320f8ee-b386-532f-9ab4-e2da9e8dc752
-- title:
--   LP: lev GL unitary
-- statement:
--   The LP construction uses the lev GL unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqOneOfUniLevi.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqOneOfUniLevi.lean#L152-L155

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
variable (hFm : Fm * Fi = 1) (hFi : Fi * Fm = 1) {g : GL (Fin n) R} (hg : g ∈ parGL (cols e Fm) lev)

theorem PI.IwaMeasEx.LP.levGL_unitary (σ : R →+* R) (Jx : Matrix (Fin n) (Fin n) R) {a : ℕ} {W : Matrix ι ι R}
    (hW : (Formalism.UG.cT σ Fm * Jx * Fm).submatrix e e = W) (hA : ALev lev a W) (hgU : g ∈ Formalism.UG.UJ σ Jx) :
    levGL e lev hFm hFi g hg ∈ Formalism.UG.UJ σ Jx := by sorry
