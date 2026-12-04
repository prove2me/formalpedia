-- Prove2me | Theorems.hex_11.hex_be.Thm_Formalism_FourierDecayAlt_P_CutBP_foldCV_congr
-- name    : Formalism.FourierDecayAlt.P.CutBP.foldCV_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:01:03.854021+00:00
-- url     : https://prove2.me/theorems/11bea123-017c-5ba3-a06b-80d1fafb4c4b
-- title:
--   Cut BP: fold CV congr
-- statement:
--   The Cut BP construction uses the fold CV congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimE.lean#L41-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimE.lean#L41-L50

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.foldCV_congr {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : ℂ) :
    ∀ (L : List (Bool × ℝ)) (f f₂ : B.Mat k r → E), (∀ x ∈ B.GV k r, f x = f₂ x) →
      ∀ x ∈ B.GV k r, L.foldr (fun a H => s • Q.CV k r (a.2 : ℂ) H) f x =
        L.foldr (fun a H => s • Q.CV k r (a.2 : ℂ) H) f₂ x
  := by sorry
