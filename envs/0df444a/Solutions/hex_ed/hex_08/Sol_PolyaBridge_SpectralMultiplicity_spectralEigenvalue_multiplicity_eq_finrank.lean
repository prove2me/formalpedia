-- Prove2me | solution 1 for PolyaBridge.SpectralMultiplicity.spectralEigenvalue_multiplicity_eq_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:34.936958+00:00
-- url     : https://prove2.me/submissions/8afa885c-726c-4db5-a869-21286ab08f94

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f5.hex_18.Thm_PolyaBridge_CompactSpectral_exists_positive_eigenfamily
public import Theorems.hex_2a.hex_d0.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_eq_last
public import Theorems.hex_d4.hex_4c.Thm_PolyaBridge_CompactSpectral_spectralEigenvalue_le_of_index_le
public import Theorems.hex_b2.hex_c4.Thm_PolyaBridge_SpectralDiscrete_eigenfamily_value_eq_spectralEigenvalue
public import Theorems.hex_4f.hex_8e.Thm_PolyaBridge_SpectralDiscrete_eventually_spectralEigenvalue_lt
public import Theorems.hex_bd.hex_4c.Thm_PolyaBridge_SpectralMultiplicity_eigenspace_finrank_eq_truncation_multiplicity

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open PolyaBridge PolyaBridge.SpectralMultiplicity
open Set Filter
open scoped InnerProductSpace Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H}
  (hCompact : IsCompactOperator T)
  (hSymmetric : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
  (hPositive : ∀ x : H, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ)
  (hInfinite : ¬ Module.Finite ℝ H)
include hCompact hSymmetric hPositive hInfinite
namespace PolyaBridge.SpectralMultiplicity
theorem _root_.solution {μ : ℝ} (hμ : 0 < μ) :
    Set.ncard {j : ℕ | 0 < j ∧ CompactSpectral.spectralEigenvalue T j = μ} =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by
  classical
  obtain ⟨n, hnBelow, hnPos⟩ :=
    ((SpectralDiscrete.eventually_spectralEigenvalue_lt
      hCompact hSymmetric hPositive hInfinite hμ).and
        (eventually_ge_atTop (1 : ℕ))).exists
  have hn : 0 < n := by omega
  obtain ⟨f⟩ := CompactSpectral.exists_positive_eigenfamily
    hCompact hSymmetric hPositive hInfinite n
  have hfBelow : f.values (n - 1) < μ := by
    rwa [f.spectralEigenvalue_eq_last hn] at hnBelow
  let I := {i : Fin n // f.values i = μ}
  let O := {j : ℕ // 0 < j ∧ CompactSpectral.spectralEigenvalue T j = μ}
  let a : I → O := fun i =>
    ⟨i.val.val + 1, by omega, by
      rw [SpectralDiscrete.eigenfamily_value_eq_spectralEigenvalue f i.val.isLt]
      exact i.property⟩
  have haInjective : Function.Injective a := by
    intro i l h
    apply Subtype.ext
    apply Fin.ext
    have hv := congrArg (fun j : O => j.val) h
    change i.val.val + 1 = l.val.val + 1 at hv
    omega
  have haSurjective : Function.Surjective a := by
    intro j
    have hjn : j.val < n := by
      by_contra hnot
      have hnJ : n ≤ j.val := Nat.le_of_not_gt hnot
      have hle := CompactSpectral.spectralEigenvalue_le_of_index_le
        hCompact hSymmetric hPositive hInfinite hn hnJ
      rw [j.property.2] at hle
      exact (not_le_of_gt hnBelow) hle
    have hi : j.val - 1 < n := by omega
    have hIndex : j.val - 1 + 1 = j.val := by have := j.property.1; omega
    have hValue : f.values (j.val - 1) = μ := by
      rw [← SpectralDiscrete.eigenfamily_value_eq_spectralEigenvalue f hi, hIndex]
      exact j.property.2
    refine ⟨⟨⟨j.val - 1, hi⟩, hValue⟩, ?_⟩
    apply Subtype.ext
    exact hIndex
  have hCard : Nat.card O = Fintype.card I := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofBijective a ⟨haInjective, haSurjective⟩)).symm
  calc
    Set.ncard {j : ℕ | 0 < j ∧ CompactSpectral.spectralEigenvalue T j = μ} =
        Fintype.card I := hCard
    _ = Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by
      simpa only [I, Nat.card_eq_fintype_card] using
        (eigenspace_finrank_eq_truncation_multiplicity hSymmetric hn f hfBelow).symm
end PolyaBridge.SpectralMultiplicity
