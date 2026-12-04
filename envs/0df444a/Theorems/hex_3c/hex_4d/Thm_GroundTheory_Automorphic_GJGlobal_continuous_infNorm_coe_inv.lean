-- Prove2me | Theorems.hex_3c.hex_4d.Thm_GroundTheory_Automorphic_GJGlobal_continuous_infNorm_coe_inv
-- name    : GroundTheory.Automorphic.GJGlobal.continuous_infNorm_coe_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:28:07.388843+00:00
-- url     : https://prove2.me/theorems/3c4db4a0-b6a3-58fc-ba24-c02d577279db
-- title:
--   GJGlobal: continuous inf Norm coe inv
-- statement:
--   The GJGlobal construction uses the continuous inf Norm coe inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeCont.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeCont.lean#L25-L33

import Mathlib
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.continuous_infNorm_coe_inv : Continuous fun g : AdelicGLn.AdelicGL K n =>
    infNorm ((g⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry
