-- Prove2me | Theorems.hex_28.hex_da.Thm_P2M_UpperTheory_Kun_c__res_c2d36b44183e
-- name    : P2M_UpperTheory_Kun_c__res_c2d36b44183e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:19.134793+00:00
-- url     : https://prove2.me/theorems/28da7a5e-8d2a-5893-80a6-adeb907e042f
-- title:
--   P2 M Upper Theory Kun c  res c2d36b44183e: P2 M Upper Theory Kun c  res c2d36b44183e
-- statement:
--   The P2 M Upper Theory Kun c  res c2d36b44183e construction uses the P2 M Upper Theory Kun c  res c2d36b44183e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L103-L104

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

theorem P2M_UpperTheory_Kun_c__res_c2d36b44183e {I Q : Cx R} {V T : Scheme.{0}} {s : ℤ} (g : V ⟶ T) (x : Sec ((LL I Q).X s) T) : c₂ (Sec.res g x) = Sec.res g (c₂ x) := by sorry

alias «UpperTheory».«Kun».«c₂_res» := P2M_UpperTheory_Kun_c__res_c2d36b44183e
