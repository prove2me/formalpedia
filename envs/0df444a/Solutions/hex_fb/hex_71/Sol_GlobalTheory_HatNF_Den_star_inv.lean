-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.star_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:54:13.406758+00:00
-- url     : https://prove2.me/submissions/318c728d-794d-4ab9-9e4d-84c959273dc1

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution {x xi y yi : A} (h : x * xi = 1) (h' : y * yi = 1) (hs : star x = y) : star xi = yi := by
  have h1 : star xi * y = 1 := by rw [← hs, ← star_mul, h, star_one]
  calc star xi = star xi * (y * yi) := by rw [h', mul_one]
    _ = star xi * y * yi := by rw [mul_assoc]
    _ = yi := by rw [h1, one_mul]
end GlobalTheory.HatNF.Den
