-- Prove2me | solution 1 for GlobalTheory.BotPairSmall.BlockK.mul_mem_OhE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:03:51.210579+00:00
-- url     : https://prove2.me/submissions/55a5a1a4-acf4-4842-8964-690bc60fd7b2

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperOfMulEqOne
import Definitions.hex_2a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruentOneDetSubOneMemIdealMulConj
import Definitions.hex_ce.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongLevRelIndexLe
import Definitions.hex_44.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLimitPowersIntegralAdelesStatement
import Definitions.hex_e0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitaryGlueIdempotentStatement
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalIdempotentDivisibleCongruentStatement
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVanishingLevelUnitBlockMulInvStab
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.BotPairSmall GlobalTheory.BotPairSmall.BlockK
namespace GlobalTheory.BotPairSmall.BlockK
theorem _root_.solution {D : D7} {a : ℕ} (M M' : Matrix (Fin a) (Fin a) (AE D)) (h : ∀ i l, M i l ∈ OhE D)
    (h' : ∀ i l, M' i l ∈ OhE D) : ∀ i l, (M * M') i l ∈ OhE D := fun i l => by
  rw [Matrix.mul_apply]; exact sum_mem fun m _ => mul_mem (h _ _) (h' _ _)
end GlobalTheory.BotPairSmall.BlockK
