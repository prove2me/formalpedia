-- Prove2me | Theorems.hex_1d.hex_c0.Thm_P2M_UpperTheory_Kun_c__d_b14370829b10
-- name    : P2M_UpperTheory_Kun_c__d_b14370829b10
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:56.496129+00:00
-- url     : https://prove2.me/theorems/1dc0fc4e-a24e-47ba-a361-0b9ebc4bfd53
-- title:
--   P2 M Upper Theory Kun c  d b14370829b10: P2 M Upper Theory Kun c  d b14370829b10
-- statement:
--   The P2 M Upper Theory Kun c  d b14370829b10 construction uses the P2 M Upper Theory Kun c  d b14370829b10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L106-L108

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

theorem P2M_UpperTheory_Kun_c__d_b14370829b10 {I Q : Cx R} {T : Scheme.{0}} (s t : ℤ) (x : Sec ((LL I Q).X s) T) : c₁ (Sec.map ((LL I Q).d s t) x) = Sec.map (I.d s t) (c₁ x) := by sorry

alias «UpperTheory».«Kun».«c₁_d» := P2M_UpperTheory_Kun_c__d_b14370829b10
