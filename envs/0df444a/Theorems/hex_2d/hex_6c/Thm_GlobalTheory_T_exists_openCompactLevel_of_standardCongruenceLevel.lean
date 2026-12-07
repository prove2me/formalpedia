-- Prove2me | Theorems.hex_2d.hex_6c.Thm_GlobalTheory_T_exists_openCompactLevel_of_standardCongruenceLevel
-- name    : GlobalTheory.T.exists_openCompactLevel_of_standardCongruenceLevel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:59:37.693454+00:00
-- url     : https://prove2.me/theorems/2d6c2e14-d05d-5b4a-9880-ac15ed3795d2
-- title:
--   T: exists open Compact Level of standard Congruence Level
-- statement:
--   The T construction uses the exists open Compact Level of standard Congruence Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenCompactLevelOfStandardCongruenceLevelStatement.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenCompactLevelOfStandardCongruenceLevelStatement.lean#L19-L22

import Mathlib
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactLevelOfStandardCongruenceLevel
import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_58.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactLevelOfStandardCongruenceLevelStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_openCompactLevel_of_standardCongruenceLevel : ∀ {D : D7} (V : HSp D) (n : ℕ) (ι : Formalism.MainNotions.StandardLatticesGL3.GA D n →* GA D V) (J : Subgroup (Formalism.MainNotions.StandardLatticesGL3.GA D n)), V.gram = 1 →
  (∀ x, IsFinPt V (ι x) x) → Function.Injective ι → ι.range = GfC V → J ≤ intG D n → IsCongLevel J →
  ∃ K : Subgroup (GL (Fin V.rank) (Lev.EAf D)), IsOpenCompactLevel V K ∧ ∀ x, Lev.finE V (ι x) ∈ K ↔ x ∈ J := by sorry
