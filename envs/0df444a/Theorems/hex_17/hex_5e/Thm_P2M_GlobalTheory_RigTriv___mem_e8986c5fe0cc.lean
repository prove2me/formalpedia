-- Prove2me | Theorems.hex_17.hex_5e.Thm_P2M_GlobalTheory_RigTriv___mem_e8986c5fe0cc
-- name    : P2M_GlobalTheory_RigTriv___mem_e8986c5fe0cc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:16:44.14942+00:00
-- url     : https://prove2.me/theorems/175ec2f6-297e-4636-968d-cc9c439c5111
-- title:
--   P2 M Global Theory Rig Triv   mem e8986c5fe0cc: P2 M Global Theory Rig Triv   mem e8986c5fe0cc
-- statement:
--   The P2 M Global Theory Rig Triv   mem e8986c5fe0cc construction uses the P2 M Global Theory Rig Triv   mem e8986c5fe0cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorRigidifiedLocallyTrivial.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorRigidifiedLocallyTrivial.lean#L26-L28

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorRigidifiedLocallyTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.RigTriv
variable {T X : Scheme.{0}}

theorem P2M_GlobalTheory_RigTriv___mem_e8986c5fe0cc (W : X.Opens) (x : W.toScheme) : W.ι x ∈ W := by sorry

alias «GlobalTheory».«RigTriv».«ι_mem» := P2M_GlobalTheory_RigTriv___mem_e8986c5fe0cc
