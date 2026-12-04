-- Prove2me | solution 1 for GlobalTheory.KTypeExists.exists_minimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:30.991204+00:00
-- url     : https://prove2.me/submissions/7845e8d7-3824-4a24-9131-78f0471da8c3

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.KTypeExists
theorem _root_.solution (S : Submodule ℂ H) [FiniteDimensional ℂ S] (hS : IsKStableOn ε σ S) (h0 : S ≠ ⊥) :
    ∃ S' : Submodule ℂ H, S' ≤ S ∧ S' ≠ ⊥ ∧ IsKStableOn ε σ S' ∧
      ∀ T : Submodule ℂ H, T ≤ S' → IsKStableOn ε σ T → T = ⊥ ∨ T = S' := by
  obtain ⟨S', ⟨hle, hne, hst⟩, hmin⟩ := (measure fun T : Submodule ℂ H => Module.finrank ℂ T).wf.has_min
    {T | T ≤ S ∧ T ≠ ⊥ ∧ IsKStableOn ε σ T} ⟨S, le_rfl, h0, hS⟩
  refine ⟨S', hle, hne, hst, fun T hT hTs => ?_⟩
  by_contra hcon
  push Not at hcon
  haveI : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le hle
  exact hmin T ⟨hT.trans hle, hcon.1, hTs⟩ (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hT hcon.2))
end GlobalTheory.KTypeExists
