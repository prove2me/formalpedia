-- Prove2me | Theorems.hex_17.hex_8f.Thm_GlobalTheory_EpsRigid_fst_ker_le_nilradical
-- name    : GlobalTheory.EpsRigid.fst_ker_le_nilradical
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:31:29.764031+00:00
-- url     : https://prove2.me/theorems/178fe1a8-a2bb-5c88-8801-79d0d2cbd7fb
-- title:
--   Eps Rigid: fst ker le nilradical
-- statement:
--   The Eps Rigid construction uses the fst ker le nilradical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutesOfCommutesDualNumberAgreeClosed.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutesOfCommutesDualNumberAgreeClosed.lean#L16-L26

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_56.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfPullbackQuotientEq
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_fe.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutesOfCommutesDualNumberAgreeClosed
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.EpsRigid

theorem GlobalTheory.EpsRigid.fst_ker_le_nilradical (k : Type) [Field k] :
    RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom ≤ nilradical (DualNumber k) := by sorry
