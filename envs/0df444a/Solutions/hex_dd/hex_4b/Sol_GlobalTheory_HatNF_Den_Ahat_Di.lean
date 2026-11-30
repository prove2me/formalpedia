-- Prove2me | solution 1 for GlobalTheory.HatNF.Den.Ahat_Di
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:54:20.009685+00:00
-- url     : https://prove2.me/submissions/2f3d9a62-44b8-42d7-b0b8-84314d4c72e7

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Theorems.hex_8b.hex_1d.Thm_GlobalTheory_HatNF_Den_D_Di
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ba.hex_bd.Thm_Formalism_FourierDecayAlt_P_shiftConjugation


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
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace GlobalTheory.HatNF.Den
theorem _root_.solution (Y : ℂ) : L.Ahat Y * L.Di = L.Di * L.Ahat (Y - 1) := by
  have h := (Formalism.FourierDecayAlt.P.shiftConjugation A r L (Y - 1)).1
  rw [sub_add_cancel] at h
  rw [← h, mul_assoc (L.Di * L.Ahat (Y - 1)) L.D L.Di, D_Di, mul_one]
end GlobalTheory.HatNF.Den
