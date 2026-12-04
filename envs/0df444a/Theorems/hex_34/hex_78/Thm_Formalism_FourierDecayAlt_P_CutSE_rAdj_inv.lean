-- Prove2me | Theorems.hex_34.hex_78.Thm_Formalism_FourierDecayAlt_P_CutSE_rAdj_inv
-- name    : Formalism.FourierDecayAlt.P.CutSE.rAdj_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:00:28.051541+00:00
-- url     : https://prove2.me/theorems/3478e936-9072-5044-8cbb-b34de8569056
-- title:
--   Cut SE: r Adj inv
-- statement:
--   The Cut SE construction uses the r Adj inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDIdentSpec.lean#L281-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDIdentSpec.lean#L281-L294

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)}
  {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable {μ : Measure (Mt k r)}

theorem Formalism.FourierDecayAlt.P.CutSE.rAdj_inv {x xi : Pr (RadSp k r z z' π π')} (hx : RAdj μ x) (h1 : x * xi = 1) (h2 : xi * x = 1)
    (ht : ∀ Ψ, RTest Ψ → RTest (xi.1 Ψ) ∧ RTest (xi.2.unop Ψ)) : RAdj μ xi := by sorry
