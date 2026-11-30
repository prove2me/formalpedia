-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.prodEquiv_realEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:02:25.624927+00:00
-- url     : https://prove2.me/submissions/8e9a3492-84c1-48a5-bead-6768b6871f4c

import Mathlib
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CongruenceSubgroup
open GroundTheory.Global
open scoped MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (h : GL (Fin 2) ℝ) : prodEquiv ℚ 2 (realEmb h) = (realInf h, 1) :=
  (prodEquiv ℚ 2).apply_symm_apply _
end GroundTheory.Automorphic.GL2Classical
