-- Prove2me | Theorems.hex_25.hex_c2.Thm_Formalism_FourierDecayAlt_P_NFx3_rep_of
-- name    : Formalism.FourierDecayAlt.P.NFx3.rep_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:17.736479+00:00
-- url     : https://prove2.me/theorems/25c2a13c-47d3-5679-8747-091bd39f535e
-- title:
--   NFx3: rep of
-- statement:
--   The NFx3 construction uses the rep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L642-L671
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L642-L671

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.NFx3.rep_of (X : ActualOps k r z z' π π') (a b : Fin 2) (m : ℕ) (ℓ : Module.End ℂ (RadSp k r z z' π π'))
    (A' : ℕ → (Mx k r → (Wq →L[ℂ] Wp)) → Mx k r → (Wq →L[ℂ] Wp))
    (hpt : ∀ (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) (g : Mx k r), (c, g) ∈ DomR k r z z' → ∀ Y : ℂ,
      tL k r z z' (Fin.last r) Y a b ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g =
        Y ^ m • ((ℓ Φ : RadSp k r z z' π π') : Fn k r (Wq →L[ℂ] Wp)) c g +
          ∑ j ∈ Finset.range m, Y ^ j • A' j ((Φ : Fn k r (Wq →L[ℂ] Wp)) c) g) :
    ∃ C : ℕ → Module.End ℂ (RadSp k r z z' π π'),
      ∀ Y, X.t Y a b = Y ^ m • ℓ + ∑ j ∈ Finset.range m, Y ^ j • C j := by sorry
