-- Prove2me | Theorems.hex_1d.hex_80.Thm_Formalism_FourierDecayAlt_P5_HerA_frameAlg
-- name    : Formalism.FourierDecayAlt.P5.HerA.frameAlg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:27:09.27746+00:00
-- url     : https://prove2.me/theorems/1d80a7a0-4fd4-4feb-81a7-bd9a383d843d
-- title:
--   Her A: frame Alg
-- statement:
--   The Her A construction uses the frame Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReflectionTransposeEntriesMem.lean#L246-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReflectionTransposeEntriesMem.lean#L246-L250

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

theorem Formalism.FourierDecayAlt.P5.HerA.frameAlg (L : LevelData A r) (st : Start A) (hL : IsStarLevel L) (hst : IsLevelStart L st)
    (hg : Gens 𝒜 L st) (w : List (Letter ℂ S)) (hA : admitted st w) (e e' : Ix S) :
    (ofWord L st w).F e e' ∈ 𝒜 ∧ (ofWord L st w).d L e e' ∈ 𝒜 := by sorry
