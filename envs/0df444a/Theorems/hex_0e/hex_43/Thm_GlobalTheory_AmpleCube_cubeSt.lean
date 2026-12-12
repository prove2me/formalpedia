-- Prove2me | Theorems.hex_0e.hex_43.Thm_GlobalTheory_AmpleCube_cubeSt
-- name    : GlobalTheory.AmpleCube.cubeSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:09:39.019419+00:00
-- url     : https://prove2.me/theorems/0e43330f-477b-5845-879c-e083f9cdbbc0
-- title:
--   Ample Cube: cube St
-- statement:
--   The Ample Cube construction uses the cube St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidCube.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidCube.lean#L76-L79

import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_0f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeTheoremPicardGroup
import Definitions.hex_12.hex_94.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsGenThetaOfIsAbelianScheme
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AmpleRigid
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpleCube
open GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.CubeThm

theorem GlobalTheory.AmpleCube.cubeSt : CubeSt := by sorry
