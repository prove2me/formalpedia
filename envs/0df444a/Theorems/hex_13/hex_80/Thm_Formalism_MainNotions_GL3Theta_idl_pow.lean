-- Prove2me | Theorems.hex_13.hex_80.Thm_Formalism_MainNotions_GL3Theta_idl_pow
-- name    : Formalism.MainNotions.GL3Theta.idl_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:17:04.730249+00:00
-- url     : https://prove2.me/theorems/138094c0-f94e-43b6-8d0a-3380657348f8
-- title:
--   GL3 Theta: idl pow
-- statement:
--   The GL3 Theta construction uses the idl pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L456-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L456-L459

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric

theorem Formalism.MainNotions.GL3Theta.idl_pow {D : D7} {idl : D.Dt ⧸ D.UO → IdE D} (hm : ∀ x y, idl (x * y) = idl x * idl y)
    (x : D.Dt ⧸ D.UO) : ∀ n : ℕ, idl (x ^ (n + 1)) = idl x ^ (n + 1)
  := by sorry
