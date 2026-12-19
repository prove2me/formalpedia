-- Prove2me | Theorems.hex_04.hex_23.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_localComp_Ev_self
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.localComp_Ev_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:29:32.517482+00:00
-- url     : https://prove2.me/theorems/0423077a-cb05-56bb-a792-12b78e90ac08
-- title:
--   GJStandard LCuspidal: local Comp Ev self
-- statement:
--   The GJStandard LCuspidal construction uses the local Comp Ev self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L246-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L246-L249

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm AdelicGLn GLnLocal
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJStandardLCuspidal.localComp_Ev_self (v : HeightOneSpectrum (𝓞 K)) (x : GL (Fin n) (v.adicCompletion K)) :
    GJStandardL.localComp n v (Ev v x) = x := by sorry
