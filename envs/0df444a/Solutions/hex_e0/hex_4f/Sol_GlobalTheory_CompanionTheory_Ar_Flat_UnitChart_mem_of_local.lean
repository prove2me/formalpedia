-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.mem_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:03:44.135571+00:00
-- url     : https://prove2.me/submissions/cbcba06c-df9d-4c61-8c41-6c053c74d8a5

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
theorem _root_.solution (R : Subalgebra ℤ Ω) (w : Ω)
    (h : ∀ q : Ideal R, q.IsPrime → ∃ a : R, a ∉ q ∧ (a : Ω) * w ∈ R) : w ∈ R := by
  let J : Ideal R :=
    { carrier := {a | (a : Ω) * w ∈ R}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        push_cast
        rw [add_mul]
        exact add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq, smul_eq_mul] at ha ⊢
        push_cast
        rw [mul_assoc]
        exact mul_mem c.2 ha }
  by_contra hw
  have hJ : J ≠ ⊤ := by
    intro hJ
    have h1 : (1 : R) ∈ J := hJ ▸ Submodule.mem_top
    apply hw
    simpa [J] using h1
  obtain ⟨q, hq, hJq⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨a, ha, haw⟩ := h q hq.isPrime
  exact ha (hJq (show a ∈ J from haw))
end GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
