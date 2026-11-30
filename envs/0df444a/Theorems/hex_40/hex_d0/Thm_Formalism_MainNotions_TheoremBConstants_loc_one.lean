-- Prove2me | Theorems.hex_40.hex_d0.Thm_Formalism_MainNotions_TheoremBConstants_loc_one
-- name    : Formalism.MainNotions.TheoremBConstants.loc_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:49:44.009006+00:00
-- url     : https://prove2.me/theorems/40d0860d-fb81-5b1f-ad7f-5f7ac283ceff
-- title:
--   Theorem BConstants: loc one
-- statement:
--   The Theorem BConstants construction uses the loc one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L313-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L313-L483

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds

theorem Formalism.MainNotions.TheoremBConstants.loc_one (D : D7) (Ch Cg Cg1 Cq Cgf Cf Cb1 Cb2 : ℝ)
    (Near : (Fin (2 * D.R.rS + D.R.k + 1) → ℝ) → (Fin (2 * D.R.rS + D.R.k + 1) → ℝ) → Prop)
    (hFr : FrameBesselBound D Cgf Cf) (hBp : BpAll D Ch Cg Cb2 Near) (h92 : BesselConjugatesEveryCell D Ch Cg1 Cq Cb1)
    (hX : ExFamC D Ch Cg1 Cq)
    (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (f : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)) (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ)
    (ka b : ℝ) (hb : 0 < b) (hL : LocOk D Ch Cg L lam0 ka b ka) (hL1 : LocOk0 D Ch Cg1 L lam0 ka b ka)
    (hf : IsKFinCoefH L.σ f) (hsec : IsSection D.R.k D.R.rS L.z L.z' μsec)
    (N : Fin (D.R.rS + 1) → ℕ) (s : Fin (D.R.rS + 1) → ℝ) (hs : ∀ l, 0 ≤ s l)
    (hR : BesselRangeNearParameter D Cg1 Cq L lam0 (2 * ∑ l, N l))
    (hLc : LocOk D Ch Cg1 L lam0 ka b ka)
    (hF2 : ((D.R.rS + 1 : ℕ) : ℝ) * (l1 L.lam lam0 + (((D.R.rS + 1) * (2 * ∑ l, N l) : ℕ) : ℝ)) ≤
      hNC L.ε lam0 / (Cq * Real.sqrt ((2 * D.R.rS + 2 : ℕ) : ℝ)))
    (hNear : ∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ,
      ∑ t, |(ν t : ℝ)| ≤ ((D.R.rS + 1) * (2 * ∑ l, N l) : ℕ) →
      Near (L.lam + fun a => (ν a : ℝ)) lam0 ∧ GapFr D Cgf L.ε (L.lam + fun a => (ν a : ℝ)))
    (γ : Point ℂ (D.R.rS + 1)) (hG : Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ ≠ 0) :
    ENNReal.ofReal ((∏ l, (1 + s l * ‖Dpt γ l‖ ^ 2) ^ N l) ^ 2 *
        ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ) * orbSq L f γ ≤
      ENNReal.ofReal ((∏ l, (1 + s l * b ^ (2 * Cb1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2)) ^ N l) ^ 2 *
        KKc D Cf Cb2 ka b (Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ)) * jNorm2 L f μsec := by sorry
