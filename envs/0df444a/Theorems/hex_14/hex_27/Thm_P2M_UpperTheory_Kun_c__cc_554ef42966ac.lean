-- Prove2me | Theorems.hex_14.hex_27.Thm_P2M_UpperTheory_Kun_c__cc_554ef42966ac
-- name    : P2M_UpperTheory_Kun_c__cc_554ef42966ac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:14.175315+00:00
-- url     : https://prove2.me/theorems/14274b42-3a3d-5e83-8e80-fff4ddc7595a
-- title:
--   P2 M Upper Theory Kun c  cc 554ef42966ac: P2 M Upper Theory Kun c  cc 554ef42966ac
-- statement:
--   The P2 M Upper Theory Kun c  cc 554ef42966ac construction uses the P2 M Upper Theory Kun c  cc 554ef42966ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L78-L88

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

theorem P2M_UpperTheory_Kun_c__cc_554ef42966ac {I Q : Cx R} {T : Scheme.{0}} {s : ℤ} (a : Sec (I.X s) T) (b : Sec (Q.X (s + -1)) T) : c₂ (cc (I := I) (Q := Q) a b) = b := by sorry

alias «UpperTheory».«Kun».«c₂_cc» := P2M_UpperTheory_Kun_c__cc_554ef42966ac
