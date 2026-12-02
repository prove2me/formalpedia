-- Prove2me | solution 1 for UnitaryProducts.PaperProof.crossing_projectors_extend
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:33:20.097762+00:00
-- url     : https://prove2.me/submissions/b6e23545-09f2-454b-ae29-5fa53f392d0d

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
public import Theorems.hex_85.hex_51.Thm_UnitaryProducts_PaperProof_crossing_interval_dense
public import Theorems.hex_6d.hex_a2.Thm_UnitaryProducts_commute_specProj
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_59.hex_05.Thm_UnitaryProducts_isStarProjection_specProj
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (H P : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hcH : ContinuousOn H (Icc (0 : ℝ) 1))
    (hcP : ContinuousOn P (Icc (0 : ℝ) 1)) (s₀ : ℝ)
    (hP : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, s ≠ s₀ →
      ∃ μ : ℝ, P s = specProj (hH s hs) {μ}) :
    ∀ s ∈ Icc (0 : ℝ) 1, IsStarProjection (P s) ∧ Commute (P s) (H s) := by
  have hoff : ∀ s ∈ Icc (0 : ℝ) 1 \ {s₀},
      IsStarProjection (P s) ∧ Commute (P s) (H s) := by
    intro s hs
    obtain ⟨μ, heq⟩ := hP s hs.1 (by simpa using hs.2)
    rw [heq]
    exact ⟨isStarProjection_specProj (hH s hs.1) {μ},
      commute_specProj (hH s hs.1) {μ}⟩
  have hsub : Icc (0 : ℝ) 1 \ {s₀} ⊆ Icc (0 : ℝ) 1 := diff_subset
  have hid : EqOn (fun s ↦ P s * P s) P (Icc (0 : ℝ) 1) :=
    Set.EqOn.of_subset_closure (fun s hs ↦ (hoff s hs).1.isIdempotentElem.eq)
      (hcP.mul hcP) hcP hsub (crossing_interval_dense s₀)
  have hstar : EqOn (fun s ↦ star (P s)) P (Icc (0 : ℝ) 1) :=
    Set.EqOn.of_subset_closure (fun s hs ↦ (hoff s hs).1.isSelfAdjoint.star_eq)
      hcP.star hcP hsub (crossing_interval_dense s₀)
  have hcomm : EqOn (fun s ↦ P s * H s) (fun s ↦ H s * P s)
      (Icc (0 : ℝ) 1) :=
    Set.EqOn.of_subset_closure (fun s hs ↦ (hoff s hs).2.eq)
      (hcP.mul hcH) (hcH.mul hcP) hsub (crossing_interval_dense s₀)
  intro s hs
  exact ⟨⟨hid hs, hstar hs⟩, hcomm hs⟩
end UnitaryProducts.PaperProof
