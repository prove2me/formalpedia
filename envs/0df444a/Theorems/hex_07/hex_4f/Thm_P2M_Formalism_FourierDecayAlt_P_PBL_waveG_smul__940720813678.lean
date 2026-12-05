-- Prove2me | Theorems.hex_07.hex_4f.Thm_P2M_Formalism_FourierDecayAlt_P_PBL_waveG_smul__940720813678
-- name    : P2M_Formalism_FourierDecayAlt_P_PBL_waveG_smul__940720813678
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:39.420482+00:00
-- url     : https://prove2.me/theorems/074f4444-bff4-5d7c-8b71-0c270286e1c1
-- title:
--   P2 M Formalism Fourier Decay Alt P PBL wave G smul  940720813678: P2 M Formalism Fourier Decay Alt P PBL wave G smul  940720813678
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBL wave G smul  940720813678 construction uses the P2 M Formalism Fourier Decay Alt P PBL wave G smul  940720813678 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RatioBound.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RatioBound.lean#L78-L83

import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_c2.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RatioBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}

theorem P2M_Formalism_FourierDecayAlt_P_PBL_waveG_smul__940720813678 {k ρ : ℕ} {Wp' Wq' : Type} [NormedAddCommGroup Wp'] [InnerProductSpace ℂ Wp']
    [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] (Bs : B.RealPlaceData k ρ Wp' Wq') (s : ℂ) (w : List C.Letter)
    (x : Wd.Ix (Fin w.length) → B.Mat k ρ → (Wq' →L[ℂ] Wp')) (c : ℂ) :
    KB.waveG Bs s w (c • x) = c • KB.waveG Bs s w x := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBL».«waveG_smul'» := P2M_Formalism_FourierDecayAlt_P_PBL_waveG_smul__940720813678
