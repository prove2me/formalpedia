-- Prove2me | Theorems.hex_2b.hex_79.Thm_Formalism_FourierDecayAlt_P5_HerB_hpk_outer
-- name    : Formalism.FourierDecayAlt.P5.HerB.hpk_outer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:41:15.494829+00:00
-- url     : https://prove2.me/theorems/2b792128-2155-5c41-8156-45b794883bc3
-- title:
--   Her B: hpk outer
-- statement:
--   The Her B construction uses the hpk outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean#L203-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean#L203-L213

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P5.HerB.hpk_outer (y : Fin (2 * r + k + 1) → ℂ) (i : Fin (2 * r + k + 1)) (hi : i.val < r ∨ r + k < i.val) :
    (Hpk k r *ᵥ y) ⟨2 * r + k - i.val, by omega⟩ = y i := by sorry
