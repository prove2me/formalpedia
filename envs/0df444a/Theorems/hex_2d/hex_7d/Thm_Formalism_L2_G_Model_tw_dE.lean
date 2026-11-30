-- Prove2me | Theorems.hex_2d.hex_7d.Thm_Formalism_L2_G_Model_tw_dE
-- name    : Formalism.L2.G.Model.tw_dE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:42:49.617677+00:00
-- url     : https://prove2.me/theorems/2d7d8d9f-ec7c-5fde-82da-9c0e3045ad60
-- title:
--   Model: tw d E
-- statement:
--   The Model construction uses the tw d E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSidePos.lean#L271-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSidePos.lean#L271-L276

import Definitions.hex_bf.hex_c3.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideLat
import Definitions.hex_3a.hex_a1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSidePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {Qq Kf : Type} [Field Qq] [Field Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (s : ℕ) {k : ℕ}

theorem Formalism.L2.G.Model.tw_dE (r p : ℕ) : la_tw ι σ s (dE k r (p : Qq)) = dE k r (p : Kf) := by sorry
