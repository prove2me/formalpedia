-- Prove2me | Theorems.hex_15.hex_d6.Thm_UpperTheory_Kun_sh_d
-- name    : UpperTheory.Kun.sh_d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:23.810498+00:00
-- url     : https://prove2.me/theorems/15d6688c-0a0c-52b9-b808-295fe8834218
-- title:
--   Kun: sh d
-- statement:
--   The Kun construction uses the sh d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MapZeroS.lean#L110-L113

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

theorem UpperTheory.Kun.sh_d (Q : Cx R) (s t : ℤ) : (sh Q).d s t = - Q.d (s + -1) (t + -1) := by sorry
