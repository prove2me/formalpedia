-- Prove2me | solution 1 for KKPSpectral.BN.exists_rankTwo_writing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:01.828163+00:00
-- url     : https://prove2.me/submissions/67db0c9f-b5fb-4d39-844a-0363f391e62d

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Theorems.hex_77.hex_28.Thm_KKPSpectral_BN_eigenvectorBasis_dotProduct_self
public import Theorems.hex_1a.hex_80.Thm_KKPSpectral_BN_eigenvectorBasis_dotProduct
public import Theorems.hex_79.hex_78.Thm_KKPSpectral_BN_isHermitian_eq_sum_smul_vecMulVec
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution [Nontrivial n] {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    ∃ (u v : n → ℝ) (α β : ℝ),
      0 ≤ β ∧ β ≤ α ∧ u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧
        X = α • vecMulVec u u + β • vecMulVec v v := by
  let hA := hX.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let i0 : n := e ⟨0, Fintype.card_pos⟩
  let i1 : n := e ⟨1, Fintype.one_lt_card⟩
  let u : n → ℝ := hA.eigenvectorBasis i0
  let v : n → ℝ := hA.eigenvectorBasis i1
  let α := hA.eigenvalues i0
  let β := hA.eigenvalues i1
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val (e.injective h)
    exact Nat.zero_ne_one this
  have hβ : 0 ≤ β := hX.eigenvalues_nonneg i1
  have hβα : β ≤ α := by
    have : hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ ≤
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hA.eigenvalues₀_antitone (Fin.zero_le _)
    simpa [α, β, i0, i1, e, IsHermitian.eigenvalues] using this
  have hu : u ⬝ᵥ u = 1 := eigenvectorBasis_dotProduct_self hA i0
  have hv : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_self hA i1
  have huv : u ⬝ᵥ v = 0 := eigenvectorBasis_dotProduct hA hne
  have htail (k : n) (hk0 : k ≠ i0) (hk1 : k ≠ i1) : hA.eigenvalues k = 0 := by
    by_contra hnz
    have hkpos : 0 < hA.eigenvalues k :=
      lt_of_le_of_ne (hX.eigenvalues_nonneg k) (Ne.symm hnz)
    have h0 : e.symm k ≠ ⟨0, Fintype.card_pos⟩ := by
      intro h
      apply hk0
      simpa [i0, e] using (e.apply_symm_apply k).symm.trans (congrArg e h)
    have h1 : e.symm k ≠ ⟨1, Fintype.one_lt_card⟩ := by
      intro h
      apply hk1
      simpa [i1, e] using (e.apply_symm_apply k).symm.trans (congrArg e h)
    have hval : 2 ≤ (e.symm k).val := by
      have : (e.symm k).val ≠ 0 ∧ (e.symm k).val ≠ 1 :=
        ⟨fun h ↦ h0 (Fin.ext h), fun h ↦ h1 (Fin.ext h)⟩
      omega
    have h0pos : 0 < hA.eigenvalues i0 := by
      have : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≥ hA.eigenvalues₀ (e.symm k) :=
        hA.eigenvalues₀_antitone (Fin.zero_le _)
      have : α ≥ hA.eigenvalues k := by
        simpa [α, i0, e, IsHermitian.eigenvalues] using this
      exact lt_of_lt_of_le hkpos this
    have h1pos : 0 < hA.eigenvalues i1 := by
      have : hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ ≥ hA.eigenvalues₀ (e.symm k) :=
        hA.eigenvalues₀_antitone
          (Fin.le_iff_val_le_val.mpr (by
            change 1 ≤ (e.symm k).val
            omega))
      have : β ≥ hA.eigenvalues k := by
        simpa [β, i1, e, IsHermitian.eigenvalues] using this
      exact lt_of_lt_of_le hkpos this
    have hsubset :
        ({i0, i1, k} : Finset n) ⊆
          univ.filter (fun j ↦ hA.eigenvalues j ≠ 0) := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      simp only [mem_filter, mem_univ, true_and]
      rcases hj with rfl | rfl | rfl
      · exact h0pos.ne'
      · exact h1pos.ne'
      · exact hnz
    have hcard3 : ({i0, i1, k} : Finset n).card = 3 := by
      have h01 : i0 ∉ ({i1, k} : Finset n) := by
        simp [mem_insert, mem_singleton, hne, hk0.symm]
      have h1k : i1 ∉ ({k} : Finset n) := by
        simp [mem_singleton, hk1.symm]
      rw [card_insert_of_notMem h01, card_insert_of_notMem h1k, card_singleton]
    have hle := card_le_card hsubset
    have hfilter :
        (univ.filter (fun j ↦ hA.eigenvalues j ≠ 0)).card =
          Fintype.card {j // hA.eigenvalues j ≠ 0} :=
      (Fintype.card_subtype _).symm
    have hrank : Fintype.card {j // hA.eigenvalues j ≠ 0} ≤ 2 := by
      rwa [← hA.rank_eq_card_non_zero_eigs]
    omega
  refine ⟨u, v, α, β, hβ, hβα, hu, hv, huv, ?_⟩
  have hx :
      X = ∑ k, hA.eigenvalues k •
        vecMulVec (hA.eigenvectorBasis k : n → ℝ)
          (hA.eigenvectorBasis k : n → ℝ) := by
    simpa [IsHermitian.eigenvectorUnitary_col_eq] using
      isHermitian_eq_sum_smul_vecMulVec hA
  have hdecomp :=
    (sum_add_sum_compl ({i0, i1} : Finset n)
      (fun k => hA.eigenvalues k •
        vecMulVec (hA.eigenvectorBasis k : n → ℝ)
          (hA.eigenvectorBasis k : n → ℝ))).symm
  have hpair :
      ∑ k ∈ ({i0, i1} : Finset n),
          hA.eigenvalues k •
            vecMulVec (hA.eigenvectorBasis k : n → ℝ)
              (hA.eigenvectorBasis k : n → ℝ) =
        α • vecMulVec u u + β • vecMulVec v v := by
    rw [sum_pair hne]
  have hrest :
      ∑ k ∈ ({i0, i1} : Finset n)ᶜ,
          hA.eigenvalues k •
            vecMulVec (hA.eigenvectorBasis k : n → ℝ)
              (hA.eigenvectorBasis k : n → ℝ) =
        0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    have hk' : k ≠ i0 ∧ k ≠ i1 := by
      simpa [mem_compl, mem_insert, mem_singleton] using hk
    simp [htail k hk'.1 hk'.2]
  rw [hx, hdecomp, hpair, hrest, add_zero]
end BN
