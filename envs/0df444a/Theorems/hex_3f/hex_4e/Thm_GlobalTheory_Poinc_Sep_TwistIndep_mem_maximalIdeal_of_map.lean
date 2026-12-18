-- Prove2me | Theorems.hex_3f.hex_4e.Thm_GlobalTheory_Poinc_Sep_TwistIndep_mem_maximalIdeal_of_map
-- name    : GlobalTheory.Poinc.Sep.TwistIndep.mem_maximalIdeal_of_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:15:22.198958+00:00
-- url     : https://prove2.me/theorems/3f4ed27d-0276-5382-9eb3-3add0dd4fba2
-- title:
--   Twist Indep: mem maximal Ideal of map
-- statement:
--   The Twist Indep construction uses the mem maximal Ideal of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaSumZetaExponentIndependentMember.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaSumZetaExponentIndependentMember.lean#L37-L40

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_71.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSumExponentsAffineTwoMembersStatement
import Definitions.hex_ad.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTermsDividingLabelGroupMemberStatement
import Definitions.hex_f9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistWeightWellDefinedOnLatticeClassStatement
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaSumZetaPowerResidueDividingLabelStatement
import Definitions.hex_81.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegMemDividingLabelsThetaModelPointStatement
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaSumZetaExponentIndependentMember
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.TwistIndep

theorem GlobalTheory.Poinc.Sep.TwistIndep.mem_maximalIdeal_of_map {R V : Type} [CommRing R] [IsLocalRing R] [CommRing V] [IsLocalRing V]
    (ev : R →+* V) {x : R} (h : ev x ∈ maximalIdeal V) : x ∈ maximalIdeal R := by sorry
