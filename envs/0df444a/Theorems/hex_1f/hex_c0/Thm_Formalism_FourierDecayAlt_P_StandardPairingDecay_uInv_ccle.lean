-- Prove2me | Theorems.hex_1f.hex_c0.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_uInv_ccle
-- name    : Formalism.FourierDecayAlt.P.StandardPairingDecay.uInv_ccle
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:38:09.181482+00:00
-- url     : https://prove2.me/theorems/1fc08e86-a7d0-5229-88ab-38a511a912b7
-- title:
--   Standard Pairing Decay: u Inv ccle
-- statement:
--   The Standard Pairing Decay construction uses the u Inv ccle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormLetterScal.lean#L15-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormLetterScal.lean#L15-L69

import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_ab.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormLetterScal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StandardPairingDecay
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
open scoped ComplexConjugate

theorem Formalism.FourierDecayAlt.P.StandardPairingDecay.uInv_ccle {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : ℝ) (m : ℕ) (σ : ℂ)
    (hσ : ‖σ‖ ≤ 2) :
    ∀ (w : List C.Letter) (x : Wd.Ix (Fin w.length) → B.Mat k r → E) (c : ℝ), (∀ e, B.CCle A m (x e) c) →
      ∀ e, B.CCle A m (KB.uInv σ w x e) (3 ^ w.length * c) ∧
        B.CCle A m (fun g => KB.uInv σ w x e g - x e g) (3 ^ w.length * ‖σ‖ * c)
  := by sorry
