-- Prove2me | Theorems.hex_39.hex_76.Thm_P2M_UpperTheory_Kun_c__d_67aa415c346b
-- name    : P2M_UpperTheory_Kun_c__d_67aa415c346b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:14.05862+00:00
-- url     : https://prove2.me/theorems/3976e28a-d6ff-585a-9dc7-e02c98db43fa
-- title:
--   P2 M Upper Theory Kun c  d 67aa415c346b: P2 M Upper Theory Kun c  d 67aa415c346b
-- statement:
--   The P2 M Upper Theory Kun c  d 67aa415c346b construction uses the P2 M Upper Theory Kun c  d 67aa415c346b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L115-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L115-L124

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_e5.hex_0f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MapZeroS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.Kun
variable {R : Type} [CommRing R]

theorem P2M_UpperTheory_Kun_c__d_67aa415c346b {I Q : Cx R} {T : Scheme.{0}} (s t : ℤ) (x : Sec ((LL I Q).X s) T) :
    c₂ (Sec.map ((LL I Q).d s t) x) = - Sec.map (Q.d (s + -1) (t + -1)) (c₂ x) := by sorry

alias «UpperTheory».«Kun».«c₂_d» := P2M_UpperTheory_Kun_c__d_67aa415c346b
