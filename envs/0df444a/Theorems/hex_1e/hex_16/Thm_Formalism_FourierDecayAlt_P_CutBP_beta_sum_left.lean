-- Prove2me | Theorems.hex_1e.hex_16.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_sum_left
-- name    : Formalism.FourierDecayAlt.P.CutBP.beta_sum_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:46:29.94692+00:00
-- url     : https://prove2.me/theorems/1e169756-1db9-5100-b04b-ccd50c22ef19
-- title:
--   Cut BP: beta sum left
-- statement:
--   The Cut BP construction uses the beta sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimBdPf.lean#L106-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimBdPf.lean#L106-L123

import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
variable [FiniteDimensional ℂ Wp]

theorem Formalism.FourierDecayAlt.P.CutBP.beta_sum_left (D : B.RealPlaceData k r Wp Wq) {A : ℝ} (hA : B.AB k r ≤ A) {ι : Type*} (c : ι → ℂ)
    (h : ι → B.Mat k r → (Wq →L[ℂ] Wp)) (hh : ∀ i, B.InCC A 5 (h i)) {G : B.Mat k r → (Wq →L[ℂ] Wp)}
    (hG : B.InCC A 5 G) (s : Finset ι) :
    B.beta D (fun g => ∑ i ∈ s, c i • h i g) G = ∑ i ∈ s, c i * B.beta D (h i) G := by sorry
