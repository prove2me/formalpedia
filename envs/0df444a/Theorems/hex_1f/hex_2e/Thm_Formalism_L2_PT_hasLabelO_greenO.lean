-- Prove2me | Theorems.hex_1f.hex_2e.Thm_Formalism_L2_PT_hasLabelO_greenO
-- name    : Formalism.L2.PT.hasLabelO_greenO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:58:17.369778+00:00
-- url     : https://prove2.me/theorems/1f2eeed9-e1cf-469c-aa79-3bc17b03384f
-- title:
--   PT: has Label O green O
-- statement:
--   The PT construction uses the has Label O green O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L94-L99

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem Formalism.L2.PT.hasLabelO_greenO (cv : LabelConv K) (hC : CuspParam K cv) {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : FDRep ℂ (GL ι K)} {f : K[X]} (h : HasLabel cv τ f) : HasLabelO (greenO cv hC) τ f := by sorry
