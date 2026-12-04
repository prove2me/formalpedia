-- Prove2me | solution 1 for GlobalTheory.ColumnNormCompare.weightTie_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:49:53.006656+00:00
-- url     : https://prove2.me/submissions/f09d7bd6-c70c-4b9b-aa0e-4c1e7e347544

import Mathlib
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_6f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightTieRec
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_ColumnNormCompare_mem_tops_rec
import Theorems.hex_24.hex_99.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BadPrimesPeriodBound_recWts_row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColumnNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recWts recSeam recGlob Twist)
open GlobalTheory GlobalTheory.ColumnNormCompare
namespace GlobalTheory.ColumnNormCompare
theorem _root_.solution : ∀ (D : D7) (large₂ : SizeData₂ D) (EX : ErrX D), (∃ n : ℕ, D.s.Del = n) → ∀ (u : D.what₂.Word),
    PlaceLogThetaBounds.WeightTie (numDatumOfParameters D large₂) (Pr := recPrimes EX) (recWts EX) (plRec D) u (codeRec large₂ u) := by
  rintro D large₂ EX ⟨n, hn⟩ u
  have hfl : ((⌊D.s.Del⌋₊ : ℕ) : ℚ) = D.s.Del := by rw [hn, Nat.floor_natCast]
  refine ⟨⟨fun τ => ⟨D.hc τ, rfl⟩, BadPrimesPeriodBound.recWts_row EX, ?_, ?_⟩, fun z => mem_tops_rec D z,
    fun z => ⟨BadPrimesPeriodBound.recWts_row EX u _, fun i => ?_⟩⟩
  · intro a b τ h
    exact (D.hcW_first a τ h).trans (D.hcW_first b τ h).symm
  · intro a b τ h
    have h' : D.R.k - 1 < D.R.k := h
    have h0 : 0 < D.R.k := by omega
    exact (D.hcW_last a τ h0).trans (D.hcW_last b τ h0).symm
  · show (D.hcW u (tauPl D z)).u i = _
    unfold NumDatum.uW
    obtain ⟨i, hi⟩ := i
    have hi' : i < D.R.k := hi
    by_cases h : 1 ≤ i ∧ i + 1 < D.R.k
    · rw [dif_pos h]
      obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      have hl : l < D.R.k - 2 := by omega
      have a := D.s.u_letter u (tauPl D z) l hl
      rw [D.hcW_v, ← hfl] at a
      exact a
    · rw [dif_neg h]
      by_cases h0 : i = 0
      · subst h0
        exact D.hcW_first u _ hi'
      · have h1 : i = D.R.k - 1 := by omega
        subst h1
        exact D.hcW_last u _ (by omega)
end GlobalTheory.ColumnNormCompare
