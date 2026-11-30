-- Prove2me | Theorems.hex_0b.hex_4e.Thm_Formalism_L2_G_Model_dE_sq_D
-- name    : Formalism.L2.G.Model.dE_sq_D
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:42:49.911243+00:00
-- url     : https://prove2.me/theorems/0b4ec246-fd1a-52b7-84a2-4e893bc42cff
-- title:
--   Model: d E sq D
-- statement:
--   The Model construction uses the d E sq D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSidePos.lean#L278-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSidePos.lean#L278-L283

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

theorem Formalism.L2.G.Model.dE_sq_D (r : ℕ) (c : Kf) (hc : c ≠ 0) : dE k r (c ^ 2) * lb_D k r c = dE k r c := by sorry
