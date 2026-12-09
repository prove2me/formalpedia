-- Prove2me | Theorems.hex_38.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_ColOpen_hcSeq_last
-- name    : Formalism.L2.GlobalTheoryTheory.ColOpen.hcSeq_last
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T07:00:06.761505+00:00
-- url     : https://prove2.me/theorems/388cd75a-6221-5314-aa04-9a6a83d0e691
-- title:
--   Col Open: hc Seq last
-- statement:
--   The Col Open construction uses the hc Seq last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/VandNHcSeqEq.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/VandNHcSeqEq.lean#L58-L64

import Definitions.hex_b6.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_CloudNonneg
import Mathlib
import Definitions.hex_0e.hex_4b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HilbertSchmidtHalfBound
import Definitions.hex_71.hex_a0.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_WeightShiftProduct
import Definitions.hex_fc.hex_95.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_LogRatioLowerBoundOfLogVandermondeGap
import Definitions.hex_94.hex_e4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_IndicatorValueMemUnitInterval
import Definitions.hex_a3.hex_9e.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_UpperPlaceHolds
import Definitions.hex_6e.hex_c2.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_VandNSuccRight
import Definitions.hex_f5.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_VandNHcSeqEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColOpen
open Formalism.BasicNotions Formalism.L2.Col Formalism.LogVandermondeBounds.StandardLattice Formalism.HermitianLattices.FormalDegreeBoundsAlt Formalism.HermitianLatticesTheory Finset
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable {W : Wts X Pr.Word R} {Δ S : ℝ} {c : X.Tau → ℝ} {code : Pr.Word → ℕ → ℕ}

theorem Formalism.L2.GlobalTheoryTheory.ColOpen.hcSeq_last (W : Wts X Pr.Word R) (u : Pr.Word) (τ : X.Tau) :
    hcSeq W u τ (R.k - 1) = -(W.bTop u τ : ℝ) - ((R.k : ℝ) - 1) / 2 := by sorry
