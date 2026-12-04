-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.encard_le_of_subset_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:03.616893+00:00
-- url     : https://prove2.me/submissions/97634295-4281-41a6-848d-568901fd61a7

import Mathlib
import Definitions.hex_ba.hex_e5.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_RconvDiff
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Theorems.hex_1a.hex_60.Thm_GroundTheory_Automorphic_CuspidalSpectrum_encard_le_of_subset_biUnion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {x : normOneGL K n} {Q V : Set (normOneGL K n)}
    (s : Finset (normOneGL K n)) (hQ : Q ⊆ ⋃ g ∈ s, (fun y => y * g) '' V) {m : ℕ}
    (hm : ∀ z : normOneGL K n, {γ : Γ₁ | γ • z ∈ (fun y => x * y) '' V}.encard ≤ m)
    (z : normOneGL K n) :
    {γ : Γ₁ | γ • z ∈ (fun y => x * y) '' Q}.encard ≤ s.card * m := by
  classical
  refine encard_le_of_subset_biUnion s (fun g => {γ : Γ₁ | γ • (z * g⁻¹) ∈ (fun y => x * y) '' V})
    (fun g _ => hm _) fun γ hγ => ?_
  obtain ⟨q, hq, hqz⟩ := hγ
  obtain ⟨g, hg, hqg⟩ := Set.mem_iUnion₂.1 (hQ hq)
  obtain ⟨v, hv, rfl⟩ := hqg
  refine Set.mem_iUnion₂.2 ⟨g, hg, v, hv, ?_⟩
  change x * v = γ • (z * g⁻¹)
  rw [Subgroup.smul_def, smul_eq_mul] at hqz ⊢
  rw [← mul_assoc, ← hqz, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
end GroundTheory.Automorphic.CuspidalSpectrum
