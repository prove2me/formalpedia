-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.exists_polyChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:35:41.06306+00:00
-- url     : https://prove2.me/submissions/7bb0c42e-612e-4faf-b8b5-ab68a7cf7e6c

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
import Definitions.hex_c7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField
import Theorems.hex_49.hex_36.Thm_GlobalTheory_polyChart_smooth_fraction_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution (K F V : Type) [Field K] [Field F] [Algebra K F] [Finite V] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra F Ω) (_ : IsScalarTower K F Ω) (x : V → Ω),
      ∀ (R₀ : Subalgebra K F) (R : Subalgebra K Ω),
        R = Algebra.adjoin K (algebraMap F Ω '' (R₀ : Set F) ∪ Set.range x) →
        (Algebra.Smooth K R₀ → Algebra.Smooth K R) ∧
        ((∀ y : F, ∃ a ∈ R₀, ∃ b ∈ R₀, b ≠ 0 ∧ y * b = a) → ∀ y : Ω, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ y * b = a) ∧
        ∀ (S : Type) [CommRing S] [Algebra K S] (ψ : R₀ →ₐ[K] S) (t : V → S), ∃! ψ' : R →ₐ[K] S,
          (∀ (a : R₀) (h : algebraMap F Ω a ∈ R), ψ' ⟨_, h⟩ = ψ a) ∧ ∀ (v : V) (h : x v ∈ R), ψ' ⟨_, h⟩ = t v :=
  ⟨FractionRing (MvPolynomial V F), inferInstance, inferInstance, inferInstance, inferInstance, _,
    GlobalTheory.polyChart_smooth_fraction_lift K F V⟩
end GlobalTheory.Reg.CellChart
