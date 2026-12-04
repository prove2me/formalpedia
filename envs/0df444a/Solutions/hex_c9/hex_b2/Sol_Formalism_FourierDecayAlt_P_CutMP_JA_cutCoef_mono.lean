-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.cutCoef_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:17:32.648783+00:00
-- url     : https://prove2.me/submissions/11bb11ce-d67d-48a4-b2eb-78ae252d654a

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_dc.hex_bd.Thm_PI_PolynomialProperness_GN_gN_ge_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
variable {S : C.HidaSetting E Wp Wq} {T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))} {v : Fin S.f}
variable {e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {Bg Dh Oh : ℝ}
variable {L : R.LevelData (MA.A (D.parOf S v) (MA.DQ (D.parOf S v))) (D.parOf S v).r}
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution {Θ : OpT S v} {d Bg Bg' : ℝ} (hB : Bg ≤ Bg') (hΘ : CutCoef S T v Θ d Bg) :
    CutCoef S T v Θ d Bg' := by
  intro Tm hTm ε hε m
  obtain ⟨C, hC⟩ := hΘ Tm hTm ε hε m
  refine ⟨max C 0, fun u w hu hw hl g hg hGg => ?_⟩
  have hg1 : 1 ≤ B.gN g := Formalism.FourierDecayAlt.P.BetaSesquilinearity.gN_ge_one hg
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpow : B.gN g ^ (d + Bg * m) ≤ B.gN g ^ (d + Bg' * m) :=
    Real.rpow_le_rpow_of_exponent_le hg1 (by nlinarith)
  have hp0 : 0 ≤ B.gN g ^ (d + Bg * m) := Real.rpow_nonneg (by linarith) _
  obtain ⟨h1, h2⟩ := hC u w hu hw hl g hg hGg
  constructor
  · calc _ ≤ C * B.gN g ^ (d + Bg * m) := h1
      _ ≤ max C 0 * B.gN g ^ (d + Bg * m) := mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
      _ ≤ max C 0 * B.gN g ^ (d + Bg' * m) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
  · calc _ ≤ C * B.gN g ^ (d + Bg * m) := h2
      _ ≤ max C 0 * B.gN g ^ (d + Bg * m) := mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
      _ ≤ max C 0 * B.gN g ^ (d + Bg' * m) := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
end Formalism.FourierDecayAlt.P.CutMP.JA
