-- Prove2me | solution 1 for GlobalTheory.Shin.LiftHc.blocks_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:40.389219+00:00
-- url     : https://prove2.me/submissions/2a119c1e-2dfa-4c98-989b-92443f98fbd5

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_cc.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLDiagonalBlocksStatement
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EveryElementIsNorm
import Definitions.hex_76.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTwistedConjIffDefinedOverBaseStatement
import Definitions.hex_16.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLiftClassFunction
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateIntoAdjoinedAlgebra
import Definitions.hex_da.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardComapMulFinsumEqFinsumFibresStatement
import Definitions.hex_3d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlocksTwistedConjBlockUpperTriangularStatement
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinConjInParStatement
import Definitions.hex_84.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftHarishChandraInductionEqTwisted
import Theorems.hex_09.hex_b0.Thm_GlobalTheory_T_diagonalBlocks_twistedConj_blockUpperTriangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.LiftHc
namespace GlobalTheory.Shin.LiftHc
theorem _root_.solution {F : Type} [Field F] (t : F →+* F) (a b n : ℕ) (hn : n = a + b)
    (p x : GL (Fin n) F) (hp : InPar a p) (hx : InPar a x) :
    tlG a (p⁻¹ * x * gal t n p) = (tlG a p)⁻¹ * tlG a x * gal t a (tlG a p) ∧
    brG a b (p⁻¹ * x * gal t n p) = (brG a b p)⁻¹ * brG a b x * gal t b (brG a b p) :=
  GlobalTheory.T.diagonalBlocks_twistedConj_blockUpperTriangular F t a b n hn p x hp hx
end GlobalTheory.Shin.LiftHc
