-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn.inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:11:38.091166+00:00
-- url     : https://prove2.me/submissions/082d29e0-0fbf-4e57-b8d2-7cb322a72cf8

import Mathlib
import Definitions.hex_6d.hex_b2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Support
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Definitions.hex_e1.hex_65.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SupportMore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
open scoped ZeroObject
universe w' u
noncomputable section
variable {X : Scheme.{u}}
open GroundTheory.Arith.SchemeCoh.Scheme GroundTheory.Arith.SchemeCoh.Scheme.Modules GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
namespace GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
theorem _root_.solution {F : X.Modules} {T₁ T₂ : Set X} (h₁ : Scheme.Modules.SupportedIn F T₁)
    (h₂ : Scheme.Modules.SupportedIn F T₂) (hT₁ : IsClosed T₁) (hT₂ : IsClosed T₂) :
    Scheme.Modules.SupportedIn F (T₁ ∩ T₂) := by
  intro U hU s
  let U₁ : X.Opens := U ⊓ ⟨T₁ᶜ, hT₁.isOpen_compl⟩
  let U₂ : X.Opens := U ⊓ ⟨T₂ᶜ, hT₂.isOpen_compl⟩
  have hcov : U ≤ U₁ ⊔ U₂ := by
    intro x hx
    by_cases hx₁ : x ∈ T₁
    · refine Or.inr ⟨hx, fun hx₂ => Set.disjoint_left.1 hU hx ⟨hx₁, hx₂⟩⟩
    · exact Or.inl ⟨hx, hx₁⟩
  refine TopCat.Sheaf.eq_of_locally_eq₂ (modulesAb F) (homOfLE inf_le_left)
    (homOfLE inf_le_left) hcov s 0 ?_ ?_
  · rw [map_zero]
    exact h₁ U₁ (Set.disjoint_left.2 fun x hx hxT => hx.2 hxT) _
  · rw [map_zero]
    exact h₂ U₂ (Set.disjoint_left.2 fun x hx hxT => hx.2 hxT) _
end GroundTheory.Arith.SchemeCoh.Scheme.Modules.SupportedIn
