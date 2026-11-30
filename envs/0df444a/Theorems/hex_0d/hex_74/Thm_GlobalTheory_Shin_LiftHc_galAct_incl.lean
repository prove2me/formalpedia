-- Prove2me | Theorems.hex_0d.hex_74.Thm_GlobalTheory_Shin_LiftHc_galAct_incl
-- name    : GlobalTheory.Shin.LiftHc.galAct_incl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:43.70005+00:00
-- url     : https://prove2.me/theorems/0d7482ce-66ba-5294-aaa9-cf7c1a756015
-- title:
--   Lift Hc: gal Act incl
-- statement:
--   The Lift Hc construction uses the gal Act incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftHarishChandraInductionEqTwisted.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftHarishChandraInductionEqTwisted.lean#L18-L20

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
import Theorems.hex_29.hex_5b.Thm_GlobalTheory_Shin_NormFibre_galAct_incl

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

theorem GlobalTheory.Shin.LiftHc.galAct_incl {F F' : Type} [Field F] [Field F'] [Algebra F F'] (n : ℕ) (t : F' ≃ₐ[F] F')
    (x : GL (Fin n) F) : galAct F F' n t (incl F F' n x) = incl F F' n x := by sorry
