-- Prove2me | Theorems.hex_09.hex_41.Thm_CrystallineSemistableComparison_Om_Nt2_zeroEquiv_eq_equivZero
-- name    : CrystallineSemistableComparison.Om.Nt2.zeroEquiv_eq_equivZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:44:55.222482+00:00
-- url     : https://prove2.me/theorems/0941f77f-bdae-59f8-b9a8-1559bd54aa7a
-- title:
--   Nt2: zero Equiv eq equiv Zero
-- statement:
--   The Nt2 construction uses the zero Equiv eq equiv Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/ZeroOne.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/ZeroOne.lean#L19-L23

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_77.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafPullConnectingCompatStatement
import Definitions.hex_f0.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechShortExactPullCompatStatement
import Definitions.hex_b0.hex_31.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_ZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Nt2
open GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison.Om.Cech

theorem CrystallineSemistableComparison.Om.Nt2.zeroEquiv_eq_equivZero {X : TopCat.{0}} (F : AbSheaf X) (W : Opens X) (x : Sheaf.H'.{0} F 0 W) :
    GlobalTheory.SiteCoh.zeroEquiv F W x = GlobalTheory.SheafLES.equivZero.{0} F W x := by sorry
