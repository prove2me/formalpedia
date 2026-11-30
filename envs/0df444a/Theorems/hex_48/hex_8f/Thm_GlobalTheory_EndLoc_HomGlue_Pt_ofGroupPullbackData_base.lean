-- Prove2me | Theorems.hex_48.hex_8f.Thm_GlobalTheory_EndLoc_HomGlue_Pt_ofGroupPullbackData_base
-- name    : GlobalTheory.EndLoc.HomGlue.Pt.ofGroupPullbackData_base
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:31:14.905352+00:00
-- url     : https://prove2.me/theorems/488ff952-2867-4982-9223-345ff36e9544
-- title:
--   Pt: of Group Pullback Data base
-- statement:
--   The Pt construction uses the of Group Pullback Data base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfGroupPullbackDataBase.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfGroupPullbackDataBase.lean#L144-L147

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_18.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsRepresentableOfCover
import Definitions.hex_c4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfGroupPullbackDataBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc GlobalTheory.EndLoc.HomGlue
variable {S : Scheme.{0}} (A B : Over S) [GrpObj A] [GrpObj B] (L : LB A.left) (M : LB B.left)
variable {A B L M}

theorem GlobalTheory.EndLoc.HomGlue.Pt.ofGroupPullbackData_base {Z : Scheme.{0}} (t : Z ⟶ S) (A' B' : Over Z) [GrpObj A'] [GrpObj B']
    (φA : A'.left ⟶ A.left) (φB : B'.left ⟶ B.left) (Φ : A' ⟶ B') (hA : IsGrpPullback A' A t φA)
    (hB : IsGrpPullback B' B t φB) (hΦ : IsMonHom Φ) (hI : LBIso (L.pull φA) ((M.pull φB).pull Φ.left)) :
    (Pt.ofData (L := L) (M := M) t A' B' φA φB Φ hA hB hΦ hI).t = t := by sorry

attribute [defeq] GlobalTheory.EndLoc.HomGlue.Pt.ofGroupPullbackData_base
