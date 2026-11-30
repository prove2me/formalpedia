-- Prove2me | Theorems.hex_47.hex_83.Thm_Formalism_MainNotions_GL3Theta_lift_eq
-- name    : Formalism.MainNotions.GL3Theta.lift_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:38:37.583414+00:00
-- url     : https://prove2.me/theorems/47836afb-6dae-50fe-a4b0-211c69421a8a
-- title:
--   GL3 Theta: lift eq
-- statement:
--   The GL3 Theta construction uses the lift eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L525-L531
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Theta.lean#L525-L531

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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

theorem Formalism.MainNotions.GL3Theta.lift_eq (D : D7) (u : D.what₂.Word) (i : ℕ) (φ : (D.mem u).C.cls i → (D.mem u).C.Y i → ℂ)
    (c' : (D.mem u).C.cls (i + 1)) :
    (D.mem u).C.K i φ c' = ∑ c, (((Nat.card ((D.mem u).C.stab i c) : ℕ) : ℂ)⁻¹) •
      ((((rhoCh D i (D.detCls u i c) : ℂˣ) : ℂ) * ((rhoCh' D i (D.detCls u (i + 1) c') : ℂˣ) : ℂ)) •
        (D.mem u).C.divDe i ((D.mem u).C.unf i c c' ((D.mem u).C.sharp i (φ c)))) := by sorry
