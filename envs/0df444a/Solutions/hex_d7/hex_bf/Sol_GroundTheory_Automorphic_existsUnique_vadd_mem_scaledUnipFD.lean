-- Prove2me | solution 1 for GroundTheory.Automorphic.existsUnique_vadd_mem_scaledUnipFD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:04:13.439488+00:00
-- url     : https://prove2.me/submissions/1bf1cbd9-49fc-4aca-b5f9-ab4fdf854e5f

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
import Theorems.hex_25.hex_ba.Thm_GroundTheory_Automorphic_mem_scaledUnipFD
import Theorems.hex_c6.hex_cb.Thm_GroundTheory_Global_existsUnique_sub_mem_fundamentalSet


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
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {r M : ℕ}
namespace GroundTheory.Automorphic
theorem _root_.solution (hM : 0 < M) (X : UPos n r → 𝔸[K]) :
    ∃! ξ : unipLattice K n r, ξ +ᵥ X ∈ scaledUnipFD K n r M := by
  have hM' : (M : K) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  set c := algebraMap K 𝔸[K] ((M : K)⁻¹) with hc
  choose k hk huniq using fun p => GroundTheory.Global.existsUnique_sub_mem_fundamentalSet K (c * X p)
  have hmul : ∀ η : K, c * algebraMap K 𝔸[K] η = algebraMap K 𝔸[K] ((M : K)⁻¹ * η) := fun η => by
    rw [hc, map_mul]
  have hmem : (fun p => algebraMap K 𝔸[K] (-((M : K) * k p))) ∈ unipLattice K n r :=
    ⟨fun p => -((M : K) * k p), funext fun p => rfl⟩
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · show (fun p => algebraMap K 𝔸[K] (-((M : K) * k p))) + X ∈ scaledUnipFD K n r M
    rw [mem_scaledUnipFD]
    intro p
    change c * (algebraMap K 𝔸[K] (-((M : K) * k p)) + X p) ∈ GroundTheory.Global.fundamentalSet K
    rw [mul_add, hmul, show (M : K)⁻¹ * -((M : K) * k p) = -k p by field_simp, map_neg, add_comm,
      ← sub_eq_add_neg]
    exact hk p
  · rintro ⟨_, η, rfl⟩ hη
    rw [mem_scaledUnipFD] at hη
    refine Subtype.ext (funext fun p => ?_)
    have h1 := hη p
    change c * (algebraMap K 𝔸[K] (η p) + X p) ∈ GroundTheory.Global.fundamentalSet K at h1
    rw [mul_add, hmul, add_comm, ← sub_neg_eq_add, ← map_neg] at h1
    have h2 := huniq p _ h1
    change algebraMap K 𝔸[K] (η p) = algebraMap K 𝔸[K] (-((M : K) * k p))
    rw [← h2]
    congr 1
    field_simp
end GroundTheory.Automorphic
