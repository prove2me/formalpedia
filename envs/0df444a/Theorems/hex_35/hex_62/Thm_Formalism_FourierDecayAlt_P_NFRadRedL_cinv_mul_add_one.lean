-- Prove2me | Theorems.hex_35.hex_62.Thm_Formalism_FourierDecayAlt_P_NFRadRedL_cinv_mul_add_one
-- name    : Formalism.FourierDecayAlt.P.NFRadRedL.cinv_mul_add_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:47:18.737039+00:00
-- url     : https://prove2.me/theorems/3562fa47-0d95-56ce-9d8c-64863dd2fd2c
-- title:
--   NFRad Red L: cinv mul add one
-- statement:
--   The NFRad Red L construction uses the cinv mul add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedL.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NFRadRedL.lean#L21-L23

import Definitions.hex_8a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedR
import Definitions.hex_0e.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedL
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRadRedL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.NFRadRedL.cinv_mul_add_one {g : Q.Mx k r} (hg : IsUnit (g + 1).det) : cinv g * (g + 1) = g - 1 := by sorry
