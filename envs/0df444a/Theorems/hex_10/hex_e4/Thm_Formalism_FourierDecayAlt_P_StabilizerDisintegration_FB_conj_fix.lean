-- Prove2me | Theorems.hex_10.hex_e4.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_FB_conj_fix
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB.conj_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:25:54.983437+00:00
-- url     : https://prove2.me/theorems/10e4e0fb-979e-55de-a601-03e1933b6792
-- title:
--   FB: conj fix
-- statement:
--   The FB construction uses the conj fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentCharacterOneOfProduct.lean#L109-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentCharacterOneOfProduct.lean#L109-L148

import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_7f.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCharacterOneOfProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB.conj_fix {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hv : v ∈ C2.UTset (r + 1)) {n : B.Mat k r} (hn : n ∈ Nset k r) (hu : C2.uMap k r z n = 1) :
    C2.tauM k r z v * n * (C2.tauM k r z v)⁻¹ ∈ Nset k r ∧
      ∀ b, (C2.tauM k r z v * n * (C2.tauM k r z v)⁻¹) *ᵥ fvec k r z b = fvec k r z b := by sorry
