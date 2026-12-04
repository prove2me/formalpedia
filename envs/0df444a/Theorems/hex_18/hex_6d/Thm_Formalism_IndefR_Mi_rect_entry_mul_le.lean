-- Prove2me | Theorems.hex_18.hex_6d.Thm_Formalism_IndefR_Mi_rect_entry_mul_le
-- name    : Formalism.IndefR.Mi.rect_entry_mul_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:02:39.756067+00:00
-- url     : https://prove2.me/theorems/186d473a-ab44-547e-a832-5aa09f74b066
-- title:
--   Mi: rect entry mul le
-- statement:
--   The Mi construction uses the rect entry mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/NormInfLeOfEntries.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/NormInfLeOfEntries.lean#L17-L25

import Definitions.hex_e6.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_Continuous
import Definitions.hex_c6.hex_47.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormInfLeOfEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {D : D7}

theorem Formalism.IndefR.Mi.rect_entry_mul_le {m n p : ℕ} (φ : AE D →+* ℂ) (X : Matrix (Fin m) (Fin n) (AE D))
    (Y : Matrix (Fin n) (Fin p) (AE D)) (i : Fin m) (j : Fin p) {bX bY : ℝ}
    (hX : ∀ i k, ‖φ (X i k)‖ ≤ bX) (hY : ∀ k j, ‖φ (Y k j)‖ ≤ bY) : ‖φ ((X * Y) i j)‖ ≤ n * (bX * bY) := by sorry
