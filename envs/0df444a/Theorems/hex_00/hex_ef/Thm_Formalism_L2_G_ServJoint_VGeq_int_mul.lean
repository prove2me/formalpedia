-- Prove2me | Theorems.hex_00.hex_ef.Thm_Formalism_L2_G_ServJoint_VGeq_int_mul
-- name    : Formalism.L2.G.ServJoint.VGeq.int_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:50:20.752005+00:00
-- url     : https://prove2.me/theorems/00ef232c-aecf-4280-953f-04197a2bfef1
-- title:
--   VGeq: int mul
-- statement:
--   The VGeq construction uses the int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/VAddEqVw.lean#L88-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/JointServices/VAddEqVw.lean#L88-L101

import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_dd.hex_1a.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_NormaliserValuationBound
import Definitions.hex_5a.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VAddEqVw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions (vAdd)
open Formalism.DivisionValues (vw)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJoint
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.L2.G.ServJoint.VGeq.int_mul {w : HeightOneSpectrum (𝓞 K)} {s : ℝ} {a : K} (c : 𝓞 K) (ha : VGeq w s a) :
    VGeq w s ((c : K) * a) := by sorry
