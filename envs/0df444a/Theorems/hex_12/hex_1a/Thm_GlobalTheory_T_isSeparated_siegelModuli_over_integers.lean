-- Prove2me | Theorems.hex_12.hex_1a.Thm_GlobalTheory_T_isSeparated_siegelModuli_over_integers
-- name    : GlobalTheory.T.isSeparated_siegelModuli_over_integers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:23:10.410054+00:00
-- url     : https://prove2.me/theorems/121a5872-9014-5389-aec1-a92f9660ab23
-- title:
--   T: is Separated siegel Moduli over integers
-- statement:
--   The T construction uses the is Separated siegel Moduli over integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSeparatedSiegelModuliOverIntegersStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSeparatedSiegelModuliOverIntegersStatement.lean#L16-L17

import Mathlib
import Definitions.hex_4f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeparatedSiegelModuliOverIntegers
import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDirectFactorOfIdempotentStatement
import Definitions.hex_03.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLineBundleEighthPowerIsoPowStatement
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_96.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeparatedSiegelModuliOverIntegersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSeparated_siegelModuli_over_integers : ∀ {g n : ℕ} (F : SFam g n (zetaAway n)), IsSeparated (toZ F.X) := by sorry
