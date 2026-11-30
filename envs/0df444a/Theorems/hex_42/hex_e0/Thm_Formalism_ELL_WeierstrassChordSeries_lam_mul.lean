-- Prove2me | Theorems.hex_42.hex_e0.Thm_Formalism_ELL_WeierstrassChordSeries_lam_mul
-- name    : Formalism.ELL.WeierstrassChordSeries.lam_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:15:14.470097+00:00
-- url     : https://prove2.me/theorems/42e0f39f-51f1-4acf-b1bc-1a2deef3f4e0
-- title:
--   Weierstrass Chord Series: lam mul
-- statement:
--   The Weierstrass Chord Series construction uses the lam mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/WChord.lean#L354-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/WChord.lean#L354-L367

import Definitions.hex_e6.hex_f7.Def_Formalism_EllipticTorsion_WChordSeries
import Definitions.hex_eb.hex_c2.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WChord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.WeierstrassChordSeries
variable {K : Type u} [Field K]

theorem Formalism.ELL.WeierstrassChordSeries.lam_mul (w : PowerSeries K) :
    (MvPowerSeries.X 1 - MvPowerSeries.X 0) * lam w = Wi w 1 - Wi w 0 := by sorry
