-- Prove2me | solution 1 for LownerHeinzCore.operatorConvexOn_one_div_add_t_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:42:27.527159+00:00
-- url     : https://prove2.me/submissions/309866bf-2886-4203-960c-306ddf046ac4

import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Theorems.hex_84.hex_fe.Thm_LownerHeinzCore_nonneg_of_spectrum_subset_Ici
import Theorems.hex_1d.hex_ae.Thm_LownerHeinzCore_cfcR_one_div_le_cfcR_one_div_of_le
import Theorems.hex_ec.hex_32.Thm_LownerHeinzCore_isSelfAdjoint_convexCombo
import Theorems.hex_d6.hex_c7.Thm_LownerHeinzCore_operatorConvexOn_one_div_Ioi
import Theorems.hex_61.hex_3f.Thm_LownerHeinzCore_cfcR_one_div_add_le_cfcR_one_div_add_of_le
attribute [local gcongr] LownerHeinzCore.cfcR_one_div_le_cfcR_one_div_of_le
attribute [local gcongr] LownerHeinzCore.cfcR_one_div_add_le_cfcR_one_div_add_of_le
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
/-- Functional calculus of the shift `x ↦ x + t` is the algebraic shift by `t`. -/
private lemma cfcR_shift_eq {t : ℝ} {X : 𝓐} (hX : IsSelfAdjoint X) :
    cfcR (fun x : ℝ ↦ x + t) X = X + algebraMap ℝ 𝓐 t := by
  dsimp [cfcR]
  simpa [cfc_id' (R := ℝ) (a := X) (ha := hX)] using
    (cfc_add_const (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (r := t)
      (f := fun x : ℝ ↦ x) (a := X) (ha := hX))
omit [Nontrivial (𝓐)] in
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
/-- Shifting by `t > 0` moves a spectrum inside `[0, ∞)` into `(0, ∞)`. -/
private lemma spectrum_cfcR_shift_subset_Ioi {t : ℝ} (ht : 0 < t) {X : 𝓐}
    (hX : IsSelfAdjoint X) (Xs : spectrum ℝ X ⊆ Set.Ici (0 : ℝ)) :
    spectrum ℝ (cfcR (fun x : ℝ ↦ x + t) X) ⊆ Set.Ioi (0 : ℝ) := by
  have hs : spectrum ℝ (cfcR (fun x : ℝ ↦ x + t) X) = (fun x : ℝ ↦ x + t) '' spectrum ℝ X := by
    dsimp [cfcR]
    simpa using
      (cfc_map_spectrum (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (a := X)
        (f := fun x : ℝ ↦ x + t) (ha := hX))
  intro x hx
  rw [hs] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa using add_pos_of_nonneg_of_pos (Set.mem_Ici.mp (Xs hy)) ht
omit [Nontrivial (𝓐)] in
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
/-- For spectra in `[0, ∞)` and `t > 0`, `cfc (x ↦ (x + t)⁻¹)` is the ring inverse of the shift. -/
private lemma cfcR_one_div_shift_eq_ringInverse {t : ℝ} (ht : 0 < t) {X : 𝓐}
    (hX : IsSelfAdjoint X) (Xs : spectrum ℝ X ⊆ Set.Ici (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ (x + t)⁻¹) X = Ring.inverse (X + algebraMap ℝ 𝓐 t) := by
  have hne : ∀ x ∈ spectrum ℝ X, x + t ≠ 0 := fun x hx ↦
    (add_pos_of_nonneg_of_pos (Set.mem_Ici.mp (Xs hx)) ht).ne'
  have h' : cfc (fun x : ℝ ↦ (x + t)⁻¹) X = Ring.inverse (cfc (fun x : ℝ ↦ x + t) X) := by
    simpa using (cfc_inv (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
      (f := fun x : ℝ ↦ x + t) (a := X) hne (ha := hX))
  simpa [cfcR_shift_eq hX] using h'
omit [Nontrivial (𝓐)] in
omit [PartialOrder 𝓐] [StarOrderedRing 𝓐] [NonnegSpectrumClass ℝ 𝓐] in
/-- For spectra in `(0, ∞)`, `cfc (x ↦ x⁻¹)` agrees with `Ring.inverse`. -/
private lemma cfcR_inv_eq_ringInverse {X : 𝓐} (hX : IsSelfAdjoint X)
    (Xs : spectrum ℝ X ⊆ Set.Ioi (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ x⁻¹) X = Ring.inverse X := by
  dsimp [cfcR]
  simpa [cfc_id' (R := ℝ) (a := X) (ha := hX)] using
    (cfc_inv (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (f := fun x : ℝ ↦ x)
      (a := X) (fun x hx ↦ (Set.mem_Ioi.mp (Xs hx)).ne') (ha := hX))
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
theorem _root_.solution :
  ∀ t : ℝ, 0 < t →
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ 1 / (x + t)) := by
  intro t ht
  dsimp [OperatorConvexOn]
  intro A B θ hA hB hθ0 hθ1 As Bs
  -- rewrite `1 / (x + t)` as `(x + t)⁻¹` for `simp`/`cfc` lemmas
  simp only [one_div]
  -- Reduce to operator convexity of `x ↦ x⁻¹` on `Ioi 0` by shifting by `t`.
  set C : 𝓐 := (1 - θ) • A + θ • B
  have hC : IsSelfAdjoint C := by simpa [C] using isSelfAdjoint_convexCombo θ hA hB
  set shift : ℝ → ℝ := fun x ↦ x + t
  set T : 𝓐 := algebraMap ℝ (𝓐) t
  have hT : IsSelfAdjoint T := by
    simpa [T] using (IsSelfAdjoint.algebraMap (A := 𝓐) (r := t)
      (hr := IsSelfAdjoint.all (t : ℝ)))
  have A_nonneg : 0 ≤ A := nonneg_of_spectrum_subset_Ici hA As
  have B_nonneg : 0 ≤ B := nonneg_of_spectrum_subset_Ici hB Bs
  have C_nonneg : 0 ≤ C := by
    simpa [C] using
      add_nonneg (smul_nonneg (sub_nonneg.mpr hθ1) A_nonneg) (smul_nonneg hθ0 B_nonneg)
  have hA_shift : cfcR shift A = A + T := by simpa [shift, T] using cfcR_shift_eq (t := t) hA
  have hB_shift : cfcR shift B = B + T := by simpa [shift, T] using cfcR_shift_eq (t := t) hB
  have hC_shift : cfcR shift C = C + T := by simpa [shift, T] using cfcR_shift_eq (t := t) hC
  set A1 : 𝓐 := A + T
  set B1 : 𝓐 := B + T
  set C1 : 𝓐 := (1 - θ) • A1 + θ • B1
  have hA1_sa : IsSelfAdjoint A1 := by
    subst A1
    exact hA.add hT
  have hB1_sa : IsSelfAdjoint B1 := by
    subst B1
    exact hB.add hT
  have specA1 : spectrum ℝ A1 ⊆ Set.Ioi (0 : ℝ) := by
    have hval : cfcR shift A = A1 := by simpa [A1] using hA_shift
    rw [← hval]
    simpa [shift] using spectrum_cfcR_shift_subset_Ioi ht hA As
  have specB1 : spectrum ℝ B1 ⊆ Set.Ioi (0 : ℝ) := by
    have hval : cfcR shift B = B1 := by simpa [B1] using hB_shift
    rw [← hval]
    simpa [shift] using spectrum_cfcR_shift_subset_Ioi ht hB Bs
  have hC1 : C1 = C + T := by
    subst A1 B1 C1
    simp [C, add_assoc, add_left_comm, add_comm, smul_add]
  have hA_inv : cfcR (fun x : ℝ ↦ (x + t)⁻¹) A = Ring.inverse A1 := by
    simpa [A1, T] using cfcR_one_div_shift_eq_ringInverse ht hA As
  have hB_inv : cfcR (fun x : ℝ ↦ (x + t)⁻¹) B = Ring.inverse B1 := by
    simpa [B1, T] using cfcR_one_div_shift_eq_ringInverse ht hB Bs
  have hC_inv : cfcR (fun x : ℝ ↦ (x + t)⁻¹) C = Ring.inverse (C + T) := by
    have hCs : spectrum ℝ C ⊆ Set.Ici (0 : ℝ) := fun x hx ↦
      Set.mem_Ici.mpr (spectrum_nonneg_of_nonneg C_nonneg hx)
    simpa [T] using cfcR_one_div_shift_eq_ringInverse ht hC hCs
  have hA1_inv : cfcR (fun x : ℝ ↦ x⁻¹) A1 = Ring.inverse A1 :=
    cfcR_inv_eq_ringInverse hA1_sa specA1
  have hB1_inv : cfcR (fun x : ℝ ↦ x⁻¹) B1 = Ring.inverse B1 :=
    cfcR_inv_eq_ringInverse hB1_sa specB1
  have hA_eq : cfcR (fun x : ℝ ↦ (x + t)⁻¹) A = cfcR (fun x : ℝ ↦ x⁻¹) A1 := by
    simp [hA_inv, hA1_inv]
  have hB_eq : cfcR (fun x : ℝ ↦ (x + t)⁻¹) B = cfcR (fun x : ℝ ↦ x⁻¹) B1 := by
    simp [hB_inv, hB1_inv]
  have specC1 : spectrum ℝ C1 ⊆ Set.Ioi (0 : ℝ) := by
    have hCs : spectrum ℝ C ⊆ Set.Ici (0 : ℝ) := fun x hx ↦
      Set.mem_Ici.mpr (spectrum_nonneg_of_nonneg C_nonneg hx)
    have hval : cfcR shift C = C1 := by simpa [hC1] using hC_shift
    rw [← hval]
    simpa [shift] using spectrum_cfcR_shift_subset_Ioi ht hC hCs
  have hC1_sa : IsSelfAdjoint C1 := by
    simpa [hC1] using (hC.add hT)
  have hC1_inv : cfcR (fun x : ℝ ↦ x⁻¹) C1 = Ring.inverse C1 :=
    cfcR_inv_eq_ringInverse hC1_sa specC1
  have hC_eq : cfcR (fun x : ℝ ↦ (x + t)⁻¹) C = cfcR (fun x : ℝ ↦ x⁻¹) C1 := by
    calc
      cfcR (fun x : ℝ ↦ (x + t)⁻¹) C
          = Ring.inverse (C + T) := hC_inv
      _ = Ring.inverse C1 := by simp [hC1]
      _ = cfcR (fun x : ℝ ↦ x⁻¹) C1 := by simpa using hC1_inv.symm
  have hconv :
      cfcR (fun x : ℝ ↦ x⁻¹) C1
        ≤ (1 - θ) • cfcR (fun x : ℝ ↦ x⁻¹) A1
          + θ • cfcR (fun x : ℝ ↦ x⁻¹) B1 := by
    simpa [one_div] using
      (operatorConvexOn_one_div_Ioi  (A := A1) (B := B1) (t := θ)
        hA1_sa hB1_sa hθ0 hθ1 specA1 specB1)
  -- conclude by rewriting everything to the shifted `1/x` convexity statement
  simpa [C, hC_eq, hA_eq, hB_eq] using hconv
end LownerHeinzCore
