-- Prove2me | Theorems.hex_1e.hex_2d.Thm_Formalism_FourierDecayAlt_P5_HerA_zfn_mem
-- name    : Formalism.FourierDecayAlt.P5.HerA.zfn_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:28:03.921886+00:00
-- url     : https://prove2.me/theorems/1e2d3ad3-86ea-4348-bcda-1402135e0957
-- title:
--   Her A: zfn mem
-- statement:
--   The Her A construction uses the zfn mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReflectionTransposeEntriesMem.lean#L129-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReflectionTransposeEntriesMem.lean#L129-L132

import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
variable {𝒜 : StarSubalgebra ℂ A}

theorem Formalism.FourierDecayAlt.P5.HerA.zfn_mem (L : LevelData A r) (hz : ∀ g ∈ zfns L, g ∈ 𝒜) :
    (io L.ζ : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 ∧ (io L.ζi : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 ∧ (io L.ζb : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 ∧
      (io L.ζbi : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 ∧ (io L.GG : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 ∧ (io L.GGi : SlopeTestRemainingChoices S A) ∈ entSub 𝒜 := by sorry
