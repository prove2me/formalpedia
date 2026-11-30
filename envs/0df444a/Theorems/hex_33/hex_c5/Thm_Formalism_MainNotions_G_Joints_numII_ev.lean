-- Prove2me | Theorems.hex_33.hex_c5.Thm_Formalism_MainNotions_G_Joints_numII_ev
-- name    : Formalism.MainNotions.G.Joints.numII_ev
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:46:05.868449+00:00
-- url     : https://prove2.me/theorems/33c51ab4-6fa7-5577-a62b-9e5bf5fa66d0
-- title:
--   Joints: num II ev
-- statement:
--   The Joints construction uses the num II ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L314-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean#L314-L563

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
set_option maxHeartbeats 2000000

theorem Formalism.MainNotions.G.Joints.numII_ev (eps : ℝ) (K : Consts) (hK : K.Nonneg) (C31 : ℝ) (h31 : 0 < C31) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D), L.sc.x = x → L.sc.eps = eps → Formalism.MainNotions.SizesAt L →
      ∀ p n' N : ℕ, p.Prime → (p : ℝ) < L.sc.p0 D.R.k → L.sc.x ^ (L.sc.eps / 4) ≤ (n' : ℝ) → n' ≤ D.R.n → N ≤ n' →
        (n' : ℝ) * L.sc.delta1 / (C31 * Real.log L.sc.x) ≤ (N : ℝ) → NumII D L K p n' N := by sorry
