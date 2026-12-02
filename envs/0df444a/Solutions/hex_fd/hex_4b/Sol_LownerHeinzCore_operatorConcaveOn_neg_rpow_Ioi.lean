-- Prove2me | solution 1 for LownerHeinzCore.operatorConcaveOn_neg_rpow_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:51.751165+00:00
-- url     : https://prove2.me/submissions/7a63f21b-4fe5-477a-bb09-24963cf3e6f7

import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Theorems.hex_a7.hex_f5.Thm_LownerHeinzCore_cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
import Theorems.hex_54.hex_75.Thm_LownerHeinzCore_OperatorAntitoneOn_mono
import Theorems.hex_9a.hex_97.Thm_LownerHeinzCore_OperatorConcaveOn_mono
import Theorems.hex_c1.hex_04.Thm_LownerHeinzCore_OperatorConvexOn_mono
import Theorems.hex_6f.hex_91.Thm_LownerHeinzCore_OperatorMonotoneOn_mono
import Theorems.hex_ec.hex_32.Thm_LownerHeinzCore_isSelfAdjoint_convexCombo
import Theorems.hex_09.hex_c9.Thm_LownerHeinzCore_one_div_operatorAntitoneOn_Ioi
import Theorems.hex_04.hex_07.Thm_LownerHeinzCore_operatorConcaveOn_rpow_Ici
import Theorems.hex_d6.hex_c7.Thm_LownerHeinzCore_operatorConvexOn_one_div_Ioi
import Theorems.hex_38.hex_42.Thm_LownerHeinzCore_spectrum_convexCombo_Ioi

attribute [local gcongr] LownerHeinzCore.cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
section
namespace LownerHeinzCore
universe u
open CFC
section Spectrum
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)] in
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
/-- The spectrum of `X ^ r` (via `cfc`) stays in `(0, ∞)` when the spectrum of `X` does. -/
private lemma spectrum_cfcR_rpow_subset_Ioi {X : 𝓐} (hX : IsSelfAdjoint X)
    (Xs : spectrum ℝ X ⊆ Set.Ioi (0 : ℝ)) (r : ℝ) :
    spectrum ℝ (cfcR (fun x : ℝ ↦ x ^ r) X) ⊆ Set.Ioi (0 : ℝ) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (spectrum ℝ X) := fun x hx ↦
    (Real.continuousAt_rpow_const x r (Or.inl (Set.mem_Ioi.mp (Xs hx)).ne')).continuousWithinAt
  have hspec : spectrum ℝ (cfcR (fun x : ℝ ↦ x ^ r) X) = (fun x : ℝ ↦ x ^ r) '' spectrum ℝ X := by
    dsimp [cfcR]
    simpa using
      (cfc_map_spectrum (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (f := fun x : ℝ ↦ x ^ r)
        (a := X) (ha := hX) (hf := hcont))
  intro y hy
  rw [hspec] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simpa using Real.rpow_pos_of_pos (Set.mem_Ioi.mp (Xs hx)) r
omit [Nontrivial (𝓐)] in
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
/-- Composing the functional calculi: `(X ^ r)⁻¹ = X ^ (-r)` for spectra in `(0, ∞)`. -/
private lemma cfcR_one_div_cfcR_rpow {X : 𝓐} (hX : IsSelfAdjoint X)
    (Xs : spectrum ℝ X ⊆ Set.Ioi (0 : ℝ)) (r : ℝ) :
    cfcR (fun x : ℝ ↦ 1 / x) (cfcR (fun x : ℝ ↦ x ^ r) X) = cfcR (fun x : ℝ ↦ x ^ (-r)) X := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (spectrum ℝ X) := fun x hx ↦
    (Real.continuousAt_rpow_const x r (Or.inl (Set.mem_Ioi.mp (Xs hx)).ne')).continuousWithinAt
  have hs : (fun x : ℝ ↦ x ^ r) '' spectrum ℝ X ⊆ ({0}ᶜ : Set ℝ) := by
    rintro y ⟨x, hx, rfl⟩
    simpa [Set.mem_compl_singleton_iff] using
      (Real.rpow_pos_of_pos (Set.mem_Ioi.mp (Xs hx)) r).ne'
  have hg : ContinuousOn (fun y : ℝ ↦ 1 / y) ((fun x : ℝ ↦ x ^ r) '' spectrum ℝ X) := by
    simpa [one_div] using (continuousOn_inv₀.mono hs)
  have hcomp :
      cfcR (fun y : ℝ ↦ 1 / y) (cfcR (fun x : ℝ ↦ x ^ r) X) =
        cfcR (fun x : ℝ ↦ 1 / (x ^ r)) X := by
    dsimp [cfcR]
    simpa [Function.comp] using
      (cfc_comp' (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (g := fun y : ℝ ↦ 1 / y)
        (f := fun x : ℝ ↦ x ^ r) (a := X) (hg := hg) (hf := hcont) (ha := hX)).symm
  rw [hcomp]
  dsimp [cfcR]
  apply cfc_congr
  intro x hx
  dsimp only
  simpa [one_div] using (Real.rpow_neg (Set.mem_Ioi.mp (Xs hx)).le r).symm
end Spectrum
end LownerHeinzCore
end

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution : ∀ p ∈ Set.Icc (-1 : ℝ) 0,
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ -(x ^ p)) := by
  intro p hp
  dsimp [OperatorConcaveOn, OperatorConvexOn]
  intro A B t hA hB ht0 ht1 As Bs
  let r : ℝ := -p
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨neg_nonneg.mpr hp.2, by simpa [r] using neg_le_neg hp.1⟩
  set C : 𝓐 := (1 - t) • A + t • B
  have hC : IsSelfAdjoint C := by simpa [C] using isSelfAdjoint_convexCombo t hA hB
  have Cs : spectrum ℝ C ⊆ Set.Ioi (0 : ℝ) := by
    simpa [C] using
      spectrum_convexCombo_Ioi  (A := A) (B := B) (t := t) hA hB ht0 ht1 As Bs
  let Ar : 𝓐 := cfcR  (fun x : ℝ ↦ x ^ r) A
  let Br : 𝓐 := cfcR  (fun x : ℝ ↦ x ^ r) B
  let Cr : 𝓐 := cfcR  (fun x : ℝ ↦ x ^ r) C
  let Dr : 𝓐 := (1 - t) • Ar + t • Br
  have h_conc : Dr ≤ Cr := neg_le_neg_iff.mp (by
    simpa [C, Ar, Br, Cr, Dr, cfcR, cfc_neg, smul_neg, add_comm] using
      (operatorConcaveOn_rpow_Ici (𝓐 := 𝓐) r hr)
        hA hB ht0 ht1 (As.trans Set.Ioi_subset_Ici_self)
          (Bs.trans Set.Ioi_subset_Ici_self))
  have hAr_sa : IsSelfAdjoint Ar := by dsimp [Ar, cfcR]; exact cfc_predicate _ _
  have hBr_sa : IsSelfAdjoint Br := by dsimp [Br, cfcR]; exact cfc_predicate _ _
  have hCr_sa : IsSelfAdjoint Cr := by dsimp [Cr, cfcR]; exact cfc_predicate _ _
  have hDr_sa : IsSelfAdjoint Dr := by
    exact isSelfAdjoint_convexCombo t hAr_sa hBr_sa
  have hspAr : spectrum ℝ Ar ⊆ Set.Ioi (0 : ℝ) := spectrum_cfcR_rpow_subset_Ioi hA As r
  have hspBr : spectrum ℝ Br ⊆ Set.Ioi (0 : ℝ) := spectrum_cfcR_rpow_subset_Ioi hB Bs r
  have hspCr : spectrum ℝ Cr ⊆ Set.Ioi (0 : ℝ) := spectrum_cfcR_rpow_subset_Ioi hC Cs r
  have hspDr : spectrum ℝ Dr ⊆ Set.Ioi (0 : ℝ) := by
    simpa [Dr] using
      spectrum_convexCombo_Ioi (A := Ar) (B := Br) (t := t) hAr_sa hBr_sa ht0 ht1 hspAr hspBr
  have h_inv1 : cfcR (fun x : ℝ ↦ 1 / x) Cr ≤ cfcR (fun x : ℝ ↦ 1 / x) Dr :=
    one_div_operatorAntitoneOn_Ioi hCr_sa hDr_sa h_conc hspCr hspDr
  have h_inv2 :
      cfcR (fun x : ℝ ↦ 1 / x) Dr
        ≤ (1 - t) • cfcR (fun x : ℝ ↦ 1 / x) Ar
          + t • cfcR (fun x : ℝ ↦ 1 / x) Br := by
    simpa [Dr] using
      (operatorConvexOn_one_div_Ioi (𝓐 := 𝓐))
        (A := Ar) (B := Br) (t := t) hAr_sa hBr_sa ht0 ht1 hspAr hspBr
  have hcompA : cfcR (fun x : ℝ ↦ 1 / x) Ar = cfcR (fun x : ℝ ↦ x ^ p) A := by
    simpa [Ar, r, neg_neg] using cfcR_one_div_cfcR_rpow hA As r
  have hcompB : cfcR (fun x : ℝ ↦ 1 / x) Br = cfcR (fun x : ℝ ↦ x ^ p) B := by
    simpa [Br, r, neg_neg] using cfcR_one_div_cfcR_rpow hB Bs r
  have hcompC : cfcR (fun x : ℝ ↦ 1 / x) Cr = cfcR (fun x : ℝ ↦ x ^ p) C := by
    simpa [Cr, r, neg_neg] using cfcR_one_div_cfcR_rpow hC Cs r
  have hmain :
      cfcR  (fun x : ℝ ↦ x ^ p) C
        ≤ (1 - t) • cfcR  (fun x : ℝ ↦ x ^ p) A
          + t • cfcR  (fun x : ℝ ↦ x ^ p) B := by
    calc
      cfcR (fun x : ℝ ↦ x ^ p) C = cfcR (fun x : ℝ ↦ 1 / x) Cr := hcompC.symm
      _ ≤ cfcR (fun x : ℝ ↦ 1 / x) Dr := h_inv1
      _ ≤ (1 - t) • cfcR (fun x : ℝ ↦ 1 / x) Ar
          + t • cfcR (fun x : ℝ ↦ 1 / x) Br := h_inv2
      _ = (1 - t) • cfcR (fun x : ℝ ↦ x ^ p) A
          + t • cfcR (fun x : ℝ ↦ x ^ p) B := by rw [hcompA, hcompB]
  simpa [C] using hmain
end LownerHeinzCore
