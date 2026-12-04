-- Prove2me | Theorems.hex_47.hex_55.Thm_Formalism_FourierDecayAlt_P_PBL_vecT_deg
-- name    : Formalism.FourierDecayAlt.P.PBL.vecT_deg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:53:48.900509+00:00
-- url     : https://prove2.me/theorems/47556449-3482-55e4-ae80-463c5065fc43
-- title:
--   PBL: vec T deg
-- statement:
--   The PBL construction uses the vec T deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondDefectNonneg.lean#L146-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondDefectNonneg.lean#L146-L204

import Definitions.hex_3c.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtEntryAppendStart
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_a5.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDefectNonneg
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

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

theorem Formalism.FourierDecayAlt.P.PBL.vecT_deg (hDT : KB.DegTop) {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq}
    {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
    {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}
    (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀)
    (F : ∀ v : Fin S.f, ℝ → B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))) (v : Fin S.f) (ε : ℝ)
    (hF : KB.CptCoef (p v).T.base (F v ε)) (s : ℕ) (hs : 2 ≤ s) (t : ℂ) (ht : t ≠ 0) (d : ℕ) (hd : d + s = S.G.r + 1)
    (w : List C.Letter) (e : Wd.Ix (Fin w.length)) (ρ : M.Ty (D.parOf S v)) {K : ℕ} (grid : Fin K → Fin (d + 1) → ℝ)
    (hinj : ∀ b, Function.Injective (grid b))
    (hcut : ∀ n : Fin K → Fin (d + 1), KB.CutWord (D.parOf S v) (S.l + 1) (KB.plusW (List.ofFn fun b => grid b (n b)) w))
    (P : C.LPt) (hP : D.ptSize P = d) :
    vecT S p F v ε s t w e ρ P =
      ((((-1 : ℂ) ^ (s - 1) / ((((S.g : ℝ) / (2 * Real.pi)) ^ S6.nuBlock S.G.r ((1 + d : ℕ) : ℤ) (s : ℤ) : ℝ) *
        Complex.I ^ (s - 1) * t)) ^ K)⁻¹) •
        ∑ n : Fin K → Fin (d + 1), (((∏ b, F7.lagCo (grid b) (n b) : ℝ) : ℂ)) •
          vecT S p F v ε s t (KB.plusW (List.ofFn fun b => grid b (n b)) w) (KB.firstSt _ e) ρ P := by sorry
