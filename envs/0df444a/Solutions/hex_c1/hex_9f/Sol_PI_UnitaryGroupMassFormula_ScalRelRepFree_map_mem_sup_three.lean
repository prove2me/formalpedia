-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.map_mem_sup_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:18.089907+00:00
-- url     : https://prove2.me/submissions/38a72fc9-8a9d-4e54-a5b4-b37482be63b6

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.UnitaryGroupMassFormula.ScalRelRepFree
theorem _root_.solution (φ : S.V →ₗ[E] S.V) {A B C A' B' C' : Submodule (𝓞 E) S.V}
    (hA : ∀ v ∈ A, φ v ∈ A') (hB : ∀ v ∈ B, φ v ∈ B') (hC : ∀ v ∈ C, φ v ∈ C') {v : S.V}
    (hv : v ∈ A ⊔ B ⊔ C) : φ v ∈ A' ⊔ B' ⊔ C' := by
  obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, map_add]
  exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left (hA a ha)))
    (Submodule.mem_sup_left (Submodule.mem_sup_right (hB b hb))))
    (Submodule.mem_sup_right (hC c hc))
end PI.UnitaryGroupMassFormula.ScalRelRepFree
