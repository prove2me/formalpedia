-- Prove2me | Theorems.hex_14.hex_bb.Thm_GlobalTheory_IsoTriv_CoeffCont_coeff_subst_eq_eval
-- name    : GlobalTheory.IsoTriv.CoeffCont.coeff_subst_eq_eval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:25:34.380866+00:00
-- url     : https://prove2.me/theorems/14bb911c-cd9b-5332-a55b-6253995f3949
-- title:
--   Coeff Cont: coeff subst eq eval
-- statement:
--   The Coeff Cont construction uses the coeff subst eq eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeriesCoeffUniformlyContinuousInCoeffsProof.lean#L68-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeriesCoeffUniformlyContinuousInCoeffsProof.lean#L68-L90

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesCoeffUniformlyContinuousInCoeffsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.CoeffCont
open MvPowerSeries

theorem GlobalTheory.IsoTriv.CoeffCont.coeff_subst_eq_eval {C : Type} [Field C] {τ σ ι : Type} [Fintype τ] [Fintype ι]
    (W : MvPowerSeries τ C) (g : ι → MvPowerSeries σ C) (hg : ∀ i, constantCoeff (g i) = 0) (α : σ →₀ ℕ) :
    ∃ Q : MvPolynomial (τ × ι) C, ∀ s : τ → ι → C,
      coeff α (subst (fun q => ∑ i, s q i • g i) W : MvPowerSeries σ C) =
        MvPolynomial.eval (fun x => s x.1 x.2) Q := by sorry
