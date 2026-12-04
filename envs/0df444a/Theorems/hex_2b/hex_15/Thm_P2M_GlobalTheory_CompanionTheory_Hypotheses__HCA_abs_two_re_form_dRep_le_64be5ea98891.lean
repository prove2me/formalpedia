-- Prove2me | Theorems.hex_2b.hex_15.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_abs_two_re_form_dRep_le_64be5ea98891
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_abs_two_re_form_dRep_le_64be5ea98891
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:04:47.553485+00:00
-- url     : https://prove2.me/theorems/2b15981c-0722-5daa-91d6-467dfd05dcb4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA abs two re form d Rep le 64be5ea98891: P2 M Global Theory Companion Theory Hypotheses  HCA abs two re form d Rep le 64be5ea98891
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA abs two re form d Rep le 64be5ea98891 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA abs two re form d Rep le 64be5ea98891 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothVectorHermitianFormGrowth.lean#L38-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothVectorHermitianFormGrowth.lean#L38-L83

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_ae.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorHermitianFormGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_abs_two_re_form_dRep_le_64be5ea98891 : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) (Q : H → H → ℂ) (Mb a : ℝ) (hadd : ∀ x y z, Q x (y + z) = Q x y + Q x z) (hsmul : ∀ (c : ℂ) x y, Q x (c • y) = c * Q x y) (hconj : ∀ x y, Q y x = star (Q x y)) (hbd : ∀ x y, ‖Q x y‖ ≤ Mb * ‖x‖ * ‖y‖) (hgrow : ∀ X ∈ HCSS.lieOf G, ∀ (t : ℝ) (x : H), (Q (π (NormedSpace.exp (t • X)) x) (π (NormedSpace.exp (t • X)) x)).re ≤ Real.exp (a * |t| * mnorm X) * (Q x x).re) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) {x : H} (hx : IsSmoothVec G π x), |2 * (Q (dRep π X x) x).re| ≤ a * mnorm X * (Q x x).re := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«abs_two_re_form_dRep_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_abs_two_re_form_dRep_le_64be5ea98891
