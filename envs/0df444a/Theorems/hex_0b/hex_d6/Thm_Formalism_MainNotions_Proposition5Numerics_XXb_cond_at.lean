-- Prove2me | Theorems.hex_0b.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_cond_at
-- name    : Formalism.MainNotions.Proposition5Numerics.XXb.cond_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:50:52.492551+00:00
-- url     : https://prove2.me/theorems/0bd6e9d0-6d35-5fce-8b96-8b7fce84044e
-- title:
--   XXb: cond at
-- statement:
--   The XXb construction uses the cond at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembXXb.lean#L59-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembXXb.lean#L59-L100

import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_17.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembXXb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.Proposition5Numerics.XXb
variable (p : ℕ) {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
  {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) (dNo : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)

theorem Formalism.MainNotions.Proposition5Numerics.XXb.cond_at {TT : Finset (Fin n')} {L₁ L₂ : ℕ} {d : Fin n' → ℕ}
    (hM : MFH p Fr TT L₁ L₂ N₁ G' deg d Y (r + K) cP) (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card)
    (δ : ZMod J × ℤ → ℕ) (j : ZMod J) (A : MvPolynomial (ℤ × Fin r) O) (B : MvPolynomial (ℤ × Fin K) O)
    (hPl : PlOK p O Fr deg Y N₁ G' cP Dt ka δ j A) (hNo : NoOK p O Fr cP Dt dNo ka j B) (u : ℕ)
    (hu : u < Dt.nL j + r) (hx : pU p O Fr Dt j u ∈ Fr.letters (segZ j)) (hW : ¬ Fr.IsW (segZ j) (pU p O Fr Dt j u)) :
    (Even (pU p O Fr Dt j u) →
      lam1S LZ {y | y ≤ pU p O Fr Dt j u} B ≤ ((Mx p O Fr cP Dt ka j (pU p O Fr Dt j u) : ℤ) : WithBot ℤ) ∧
      ((Mx p O Fr cP Dt ka j (pU p O Fr Dt j u) + (mStar p Fr (r + K) N₁ (p ^ G') cP : ℤ) : ℤ) : WithTop ℤ) ≤
        valS LZ {y | y < pU p O Fr Dt j u} A) ∧
    (¬ Even (pU p O Fr Dt j u) →
      lam1S LZ {y | y < pU p O Fr Dt j u} B ≤ ((Mx p O Fr cP Dt ka j (pU p O Fr Dt j u) : ℤ) : WithBot ℤ) ∧
      ((Mx p O Fr cP Dt ka j (pU p O Fr Dt j u) + (mStar p Fr (r + K) N₁ (p ^ G') cP : ℤ) : ℤ) : WithTop ℤ) ≤
        valS LZ {y | y ≤ pU p O Fr Dt j u} A) ∧
    geR (valS LZ {y | y < pU p O Fr Dt j u} A)
      (Bo p Fr deg (segZ j) (pU p O Fr Dt j u) / 2 - sl p Fr deg Y (r + K) (segZ j) (pU p O Fr Dt j u)) := by sorry
