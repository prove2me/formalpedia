-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.AN.finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:47:12.675132+00:00
-- url     : https://prove2.me/submissions/f5a44c2c-8759-434f-abf2-a56434b24109

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass
import Theorems.hex_31.hex_c8.Thm_GlobalTheory_CompanionTheory_AlmostFinite_AN_mono
import Theorems.hex_5c.hex_7b.Thm_GlobalTheory_CompanionTheory_AlmostFinite_AN_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory.CompanionTheory.AlmostFinite
namespace AN
theorem _root_.solution {I : Ideal R} {c : R}
    (hc : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    {A : Submodule R M} (hA : AN c A) (T : Finset M) (hT : ∀ t ∈ T, ∀ i ∈ I, i • t ∈ A) :
    AN c (A ⊔ Submodule.span R (T : Set M)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hA
  | insert a s _ ih =>
    have h := AN.step hc (A := A ⊔ Submodule.span R (s : Set M)) (x := a)
      (fun i hi => Submodule.mem_sup_left (hT a (Finset.mem_insert_self _ _) i hi))
      (ih fun t ht => hT t (Finset.mem_insert_of_mem ht))
    refine h.mono ?_
    rw [Finset.coe_insert, Submodule.span_insert]
    exact sup_le (le_sup_of_le_left le_sup_left)
      (sup_le le_sup_right (le_sup_of_le_left le_sup_right))
end AN
end GlobalTheory.CompanionTheory.AlmostFinite
