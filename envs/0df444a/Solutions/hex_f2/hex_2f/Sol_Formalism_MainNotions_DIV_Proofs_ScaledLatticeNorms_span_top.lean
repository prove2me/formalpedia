-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:56.868702+00:00
-- url     : https://prove2.me/submissions/b698880a-367b-4e29-ad36-64f72e8091f8

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution (A RP : HLat K) (e : Module.End K A.V) (j : RP.V →ₗ[K] A.V)
    (hj : Function.Injective j) (hrange : LinearMap.range j = LinearMap.range e)
    (n : ℕ) (hn0 : n ≠ 0)
    (hn : ∀ y ∈ cutE A e A.L, ∃ x ∈ RP.L, j x = ((n : ℕ) : K) • y)
    (hspan : Submodule.span K (cutE A e A.L : Set A.V) = LinearMap.range e) :
    Submodule.span K (RP.L : Set RP.V) = ⊤ := by
  have hnK : ((n : ℕ) : K) ≠ 0 := by exact_mod_cast hn0
  have h1 : LinearMap.range e ≤ (Submodule.span K (RP.L : Set RP.V)).map j := by
    rw [← hspan, Submodule.span_le]
    intro y hy
    obtain ⟨x, hx, hxe⟩ := hn y hy
    have : y = ((n : ℕ) : K)⁻¹ • j x := by rw [hxe, smul_smul, inv_mul_cancel₀ hnK, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ ⟨x, Submodule.subset_span hx, rfl⟩
  rw [← hrange, LinearMap.range_eq_map] at h1
  exact eq_top_iff.2 ((Submodule.map_le_map_iff_of_injective hj _ _).1 h1)
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
