-- Prove2me | Theorems.hex_14.hex_de.Thm_Formalism_BasicNotions_CmpTie_Incl_jOC_zero
-- name    : Formalism.BasicNotions.CmpTie.Incl.jOC_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:53:05.771124+00:00
-- url     : https://prove2.me/theorems/14dee1e2-75d6-5999-b645-3978670561f0
-- title:
--   Incl: j OC zero
-- statement:
--   The Incl construction uses the j OC zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/JOCZero.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/JOCZero.lean#L14-L21

import Definitions.hex_94.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZeroEquiv
import Definitions.hex_89.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Zt2
import Definitions.hex_12.hex_aa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Zt3
import Definitions.hex_1f.hex_91.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_JOCZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
set_option maxHeartbeats 200000

theorem Formalism.BasicNotions.CmpTie.Incl.jOC_zero (a : Reformulated.AutPerF.AcrisZero l (Cmp6.OC l)) :
    jOC l (algebraMap _ (Reformulated.AutPerF.Acris l (Cmp6.OC l)) a) =
      algebraMap (Reformulated.AutPerF.AinfInv l (Cmp6.OC l)) _ (a : Reformulated.AutPerF.AinfInv l (Cmp6.OC l)) := by sorry
