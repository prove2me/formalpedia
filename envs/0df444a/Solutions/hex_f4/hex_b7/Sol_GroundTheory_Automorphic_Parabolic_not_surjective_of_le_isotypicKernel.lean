-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.not_surjective_of_le_isotypicKernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:29:01.719572+00:00
-- url     : https://prove2.me/submissions/3b834087-b15a-4257-88cf-ef2bc31cb830

import Mathlib
import Definitions.hex_2c.hex_58.Def_GroundTheory_AutomorphicForms_CuspidalSplittingProjective
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Theorems.hex_4b.hex_eb.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_toRepresentation
import Theorems.hex_82.hex_9d.Thm_GroundTheory_Automorphic_Parabolic_mem_isotypicKernel
import Theorems.hex_c1.hex_37.Thm_GroundTheory_Automorphic_Parabolic_exists_extend_of_isSupercuspidal
import Theorems.hex_47.hex_45.Thm_GroundTheory_Automorphic_Parabolic_exists_lift_of_isSupercuspidal
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ (GL (Fin n) F) V} {ρ : Representation ℂ (GL (Fin n) F) U}
  {ω : GL (Fin n) F → ℂ}
variable [π.IsIrreducible] (hπ : IsSmooth π) (hsc : IsSupercuspidal π)
  (hωπ : HasCentralChar π ω) (hρ : IsSmooth ρ) (hωρ : HasCentralChar ρ ω)
include hπ hsc hωπ hρ hωρ
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (A : Subrepresentation ρ)
    (hA : A.toSubmodule ≤ isotypicKernel π ρ)
    (p : Representation.IntertwiningMap A.toRepresentation π) : ¬ Surjective p := by
  intro hp
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  obtain ⟨s, hs⟩ := exists_lift_of_isSupercuspidal hπ hsc hωπ (isSmooth_toRepresentation hρ A)
    (hωρ.toRepresentation A) p hp (Representation.IntertwiningMap.id π)
  have hps : ∀ x, p (s x) = x := fun x =>
    congrArg (fun φ : Representation.IntertwiningMap π π => φ x) hs
  let i := (subrepIncl A).comp s
  have hi : Injective i := fun x y hxy => by
    have h1 : s x = s y := Subtype.ext hxy
    rw [← hps x, ← hps y, h1]
  obtain ⟨Fm, hFm⟩ := exists_extend_of_isSupercuspidal hπ hsc hωπ hπ hρ hωρ i hi
    (Representation.IntertwiningMap.id π)
  have h1 : Fm (i x₀) = x₀ :=
    congrArg (fun φ : Representation.IntertwiningMap π π => φ x₀) hFm
  have h2 : Fm (i x₀) = 0 := mem_isotypicKernel.1 (hA (s x₀).2) Fm
  exact hx₀ (h1.symm.trans h2)
end GroundTheory.Automorphic.Parabolic
