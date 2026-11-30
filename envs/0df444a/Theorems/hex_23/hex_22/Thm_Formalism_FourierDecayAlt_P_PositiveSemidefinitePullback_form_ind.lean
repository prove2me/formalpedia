-- Prove2me | Theorems.hex_23.hex_22.Thm_Formalism_FourierDecayAlt_P_PositiveSemidefinitePullback_form_ind
-- name    : Formalism.FourierDecayAlt.P.PositiveSemidefinitePullback.form_ind
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:20:49.443809+00:00
-- url     : https://prove2.me/theorems/2322a81a-ac7e-410a-a94a-d9c515b5b2d9
-- title:
--   Positive Semidefinite Pullback: form ind
-- statement:
--   The Positive Semidefinite Pullback construction uses the form ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveSemidefinitePullback.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveSemidefinitePullback.lean#L34-L41

import Mathlib
import Definitions.hex_31.hex_97.Def_Formalism_HermitianCurvature_StatementTB
import Definitions.hex_b1.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveSemidefinitePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PositiveSemidefinitePullback
open Finset Matrix Formalism.FourierDecayAlt.TB Formalism.FourierDecayAlt.TB.Data
open scoped ComplexOrder
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PositiveSemidefinitePullback.form_ind {α : Type} (Y A : Finset α) (hA : A ⊆ Y) (k : α → α → ℂ) :
    ((Matrix.of fun x y : Y => k x y) *ᵥ ind Y A) ⬝ᵥ star (ind Y A) = ∑ p ∈ A, ∑ q ∈ A, k p q := by sorry
