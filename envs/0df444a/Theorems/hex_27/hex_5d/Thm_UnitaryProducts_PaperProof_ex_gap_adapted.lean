-- Prove2me | Theorems.hex_27.hex_5d.Thm_UnitaryProducts_PaperProof_ex_gap_adapted
-- name    : UnitaryProducts.PaperProof.ex_gap_adapted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:18:48.419499+00:00
-- url     : https://prove2.me/theorems/275d87fd-cb50-5f9f-acba-b39fd084ed9b
-- title:
--   Paper Proof: ex gap adapted
-- statement:
--   **Example 5.1** (`ex:gap-adapted`): the gap-adapted path satisfies the
--   unit-step hypotheses at width two, with the three displayed derivative bounds.
--   The proof checks Weyl regularity, ODE normalization, and the derivative bounds;
--   The least-eigenvalue spectral projectors commute with the endpoint Hamiltonians;
--   Example 4.5 gives the truncated-product bound for every continuous leakage bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L473-L569
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GapAdapted.lean#L473-L569

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)

theorem UnitaryProducts.PaperProof.ex_gap_adapted (H₀ H₁ : 𝕄) (h₀ : H₀.IsHermitian) (h₁ : H₁.IsHermitian)
    (hn₀ : ‖H₀‖ ≤ 1) (hn₁ : ‖H₁‖ ≤ 1)
    (Γ : ℝ → ℝ) (hΓ : ∀ x ∈ Icc (0 : ℝ) 1, IsLeastGap H₀ H₁ h₀ h₁ x (Γ x))
    (Γstar : ℝ) (hΓstar : 0 < Γstar) (hΓlow : ∀ x ∈ Icc (0 : ℝ) 1, Γstar ≤ Γ x)
    (p : ℝ) (hp : 1 < p) (u : ℝ → ℝ) (hu0 : u 0 = 0)
    (hurange : MapsTo u (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hu : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u ((∫ x in (0 : ℝ)..1, Γ x ^ (-p)) * Γ (u s) ^ p) (Icc 0 1) s) :
    let cp := ∫ x in (0 : ℝ)..1, Γ x ^ (-p)
    let H := fun s ↦ gapInterp H₀ H₁ (u s)
    let Hd := fun s ↦ (cp * Γ (u s) ^ p) • (H₁ - H₀)
    u 1 = 1 ∧ H 0 = H₀ ∧ H 1 = H₁ ∧
    (IsTimeDepHamiltonian H) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s) ∧
    DifferentiableOn ℝ H (Icc (0 : ℝ) 1) ∧
    ContinuousOn Hd (Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, derivWithin H (Icc (0 : ℝ) 1) s = Hd s) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ i k,
      |(gapInterp_hermitian h₀ h₁ (u s)).eigenvalues i -
        (gapInterp_hermitian h₀ h₁ (u s)).eigenvalues k| ≤ 2) ∧
    (2 : ℝ) < 2 * π ∧
    ‖Hd 0‖ + ‖Hd 1‖ = cp * ‖H₁ - H₀‖ * (Γ 0 ^ p + Γ 1 ^ p) ∧
    unitSupNorm Hd ≤ 2 ^ p * cp * ‖H₁ - H₀‖ ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ p * 4 ^ p * cp ^ 2 * ‖H₁ - H₀‖ ^ 2 * |t - s|) ∧
    (let P := specProj h₀ {h₀.eigenvalues₀ ⟨Fin.last d, by simp⟩}
     let Q := specProj h₁ {h₁.eigenvalues₀ ⟨Fin.last d, by simp⟩}
     IsStarProjection P ∧ IsStarProjection Q ∧ Commute P (H 0) ∧ Commute Q (H 1) ∧
     ∀ (U : ℝ → 𝕄) (T k : ℕ), 0 < T →
       IsEvolution (fun t ↦ H (t / T)) U 0 T →
       ∀ (C : NNReal) (δ : ℝ), 0 < δ → ‖(1 - Q) * U T * P‖ ≤ (C : ℝ) / T →
       let σ := ⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin (d + 1),
         (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card
       2 * ((C : ℝ) + hamiltonianEnergy 2
         (p * 4 ^ p * cp ^ 2 * ‖H₁ - H₀‖ ^ 2) H) / δ ≤ T →
       Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ δ / (2 * T) →
       ‖(1 - Q) * (unitProduct (fun s ↦ scalarEntryMap (truncBits k) (H s)) T).1 * P‖ ≤ δ) := by sorry
