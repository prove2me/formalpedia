-- Prove2me | Theorems.hex_20.hex_bc.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_const_match
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.const_match
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:19:38.066488+00:00
-- url     : https://prove2.me/theorems/20bcc74e-c9c7-58e8-a99b-62b3687c828d
-- title:
--   Germ Rate Split: const match
-- statement:
--   The Germ Rate Split construction uses the const match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L158-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L158-L293

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.GermRateSplit.const_match (S : C.HidaSetting E Wp Wq) (hg : 0 < S.g) (b s : ℕ) (hb : 1 ≤ b) (hs : 2 ≤ s)
    (hbs : b + s = S.G.r + 2) (hk : 1 ≤ S.G.k) (h : C.LPt) (hsz : D.ptSize h = b - 1) :
    ∃ Kh : ℝ,
      (∀ x D : ℂ, x ≠ 0 → D ≠ 0 →
        ‖x‖ ^ (s - 1) * (√(KB.dlB S (S.G.r + 1) 1))⁻¹ *
            (√(PBL.nnS S (h ++ [(s - 1, x⁻¹), (1, x ^ (s - 1) * D)])) /
              PBL.bS S (h ++ [(s - 1, x⁻¹), (1, x ^ (s - 1) * D)])) *
            (qU ^ ((s - 1) + (Fintype.card (G.UT (s - 1)) + (s - 1))))⁻¹ =
          Kh * ‖D‖ ^ (S.G.k - 1) * ‖lam1 S s * x⁻¹‖ ^ ((s - 1) ^ 2) *
            (√((Complex.normSq (x ^ (s - 1) * D) - S.T * S.T') ^ (S.G.k - 1)) /
              ‖x ^ (s - 1) * D‖ ^ (S.G.k - 1))) ∧
      (∀ z : ℂ, z ≠ 0 →
        ((s : ℝ) * ‖z‖ ^ (s - 1))⁻¹ * (√(KB.dlB S b s))⁻¹ *
            (√(PBL.nnS S (h ++ [(s, z)])) / PBL.bS S (h ++ [(s, z)])) * (qU ^ Fintype.card (G.UT s))⁻¹ =
          Kh * ‖z ^ s‖ ^ (S.G.k - 1) * ((s : ℝ)⁻¹ * ‖lam2 S s * z‖ ^ ((s - 1) ^ 2))) := by sorry
