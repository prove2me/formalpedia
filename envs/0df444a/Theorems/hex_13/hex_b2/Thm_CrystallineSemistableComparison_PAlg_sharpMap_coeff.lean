-- Prove2me | Theorems.hex_13.hex_b2.Thm_CrystallineSemistableComparison_PAlg_sharpMap_coeff
-- name    : CrystallineSemistableComparison.PAlg.sharpMap_coeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:35.838642+00:00
-- url     : https://prove2.me/theorems/13b24fca-7ff0-5f2b-8b37-2bb259c20ac6
-- title:
--   PAlg: sharp Map coeff
-- statement:
--   The PAlg construction uses the sharp Map coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ConstantCoeffSurjective.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ConstantCoeffSurjective.lean#L87-L88

import Mathlib
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)

theorem CrystallineSemistableComparison.PAlg.sharpMap_coeff (x : A.W) : A.aToU1 (x.coeff 0) = Ideal.Quotient.mk _ (A.th x) := by sorry
