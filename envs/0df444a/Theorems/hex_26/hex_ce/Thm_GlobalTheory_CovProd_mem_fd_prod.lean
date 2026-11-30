-- Prove2me | Theorems.hex_26.hex_ce.Thm_GlobalTheory_CovProd_mem_fd_prod
-- name    : GlobalTheory.CovProd.mem_fd_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:54:43.585707+00:00
-- url     : https://prove2.me/theorems/26cea292-a325-56e3-969c-2da9fdfc9660
-- title:
--   Cov Prod: mem fd prod
-- statement:
--   The Cov Prod construction uses the mem fd prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteLatticeCovolumeSplitLatticeProd.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteLatticeCovolumeSplitLatticeProd.lean#L35-L42

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_18.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfiniteLatticeCovolumeSplitLatticeProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
open GlobalTheory.LatFacts Module
noncomputable section
open GlobalTheory GlobalTheory.CovProd
variable (E : Type) [Field E] [NumberField E] (k : ℕ)

theorem GlobalTheory.CovProd.mem_fd_prod {ι κ : Type} [Fintype ι] [Fintype κ] (b : Basis ι ℝ (VecInf E 1)) (c : Basis κ ℝ (VecInf E k))
    (x : VecInf E (k + 1)) :
    x ∈ ZSpan.fundamentalDomain ((b.prod c).map (splitVec E k)) ↔
      ((splitVec E k).symm x).1 ∈ ZSpan.fundamentalDomain b ∧
        ((splitVec E k).symm x).2 ∈ ZSpan.fundamentalDomain c := by sorry
