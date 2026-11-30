-- Prove2me | Theorems.hex_21.hex_a9.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_poly_deriv_succ
-- name    : Formalism.FourierDecayAlt.P.StandardCharacterExists.poly_deriv_succ
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:26:49.196602+00:00
-- url     : https://prove2.me/theorems/21a959cc-1699-4845-9c67-d6021bf0681e
-- title:
--   Standard Character Exists: poly deriv succ
-- statement:
--   The Standard Character Exists construction uses the poly deriv succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StandardCharacterExists.lean#L181-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StandardCharacterExists.lean#L181-L195

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_bd.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardCharacterExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.G Matrix MeasureTheory Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StandardCharacterExists

theorem Formalism.FourierDecayAlt.P.StandardCharacterExists.poly_deriv_succ (m : ℕ) (c : ℕ → ℂ) :
    HasDerivAt (fun t : ℂ => ∑ j ∈ Finset.range (m + 1 + 1), c j * t ^ (m + 1 - j)) (c m) 0 := by sorry
