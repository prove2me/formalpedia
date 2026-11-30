-- Prove2me | Theorems.hex_0a.hex_d9.Thm_PI_UnitaryGroupMassFormula_GsFr_part_eq
-- name    : PI.UnitaryGroupMassFormula.GsFr.part_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:56:52.863705+00:00
-- url     : https://prove2.me/theorems/0ad906ac-4049-529c-a2c2-4d2ca8e757ee
-- title:
--   Gs Fr: part eq
-- statement:
--   The Gs Fr construction uses the part eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/PartEq.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/PartEq.lean#L15-L31

import Definitions.hex_dc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermXGen
import Definitions.hex_5c.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PartEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.part_eq {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {h m : B.Mat k r} (hh : h ∈ UWset k r z)
    (hm : m ∈ Nset k r) (hX : ∀ a : Fin r, (h * m) *ᵥ bvec (eI k r a) = bvec (eI k r a))
    {w w' x x' : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) (hw' : inWb k r w') (hx : x ∈ Xsp k r)
    (hx' : x' ∈ Xsp k r) (e : (h * m) *ᵥ (w + x) = w' + x') : h *ᵥ w = w' := by sorry
