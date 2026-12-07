-- Prove2me | Theorems.hex_26.hex_79.Thm_Formalism_BasicNotions_CmpTie_zB_eq
-- name    : Formalism.BasicNotions.CmpTie.zB_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:53:03.84661+00:00
-- url     : https://prove2.me/theorems/26797bb7-267b-5c9a-9177-8965db607103
-- title:
--   Cmp Tie: z B eq
-- statement:
--   The Cmp Tie construction uses the z B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/CFPlain.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/CFPlain.lean#L13-L18

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_12.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFPlain
import Theorems.hex_57.hex_a1.Thm_Formalism_BasicNotions_CmpTie_Compat_zB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
set_option maxHeartbeats 200000

theorem Formalism.BasicNotions.CmpTie.zB_eq (z : ℤ_[l]) : Per.zB l z = algebraMap ℚ_[l] (Reformulated.AutPerF.Bcris l (Cmp6.OC l)) (z : ℚ_[l]) := by sorry
