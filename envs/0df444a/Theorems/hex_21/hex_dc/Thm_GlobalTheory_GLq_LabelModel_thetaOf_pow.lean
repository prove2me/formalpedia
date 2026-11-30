-- Prove2me | Theorems.hex_21.hex_dc.Thm_GlobalTheory_GLq_LabelModel_thetaOf_pow
-- name    : GlobalTheory.GLq.LabelModel.thetaOf_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:25:57.267264+00:00
-- url     : https://prove2.me/theorems/21dc5691-8332-456c-bdbb-bbcc985bd22b
-- title:
--   Label Model: theta Of pow
-- statement:
--   The Label Model construction uses the theta Of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfPow.lean#L160-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfPow.lean#L160-L166

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelModel
variable (g : ℕ) [hg : Fact g.Prime]

theorem GlobalTheory.GLq.LabelModel.thetaOf_pow (L : LabelDatum g) {d : ℕ} (hd : 0 < d) {x : Formalism.CyclotomicNorms.Fbar g} (hx : x ^ (g ^ d - 1) = 1) (n : ℕ) :
    thetaOf L d x (L.gen d ^ n) = L.teich x ^ n := by sorry
