-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.BS.of_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:55.180124+00:00
-- url     : https://prove2.me/submissions/7f34034b-4d8e-49cd-a50d-87d796c1fce6

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion
import Theorems.hex_54.hex_94.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_of_pow
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_ef.hex_86.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_cyclic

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
universe w
variable {R : Type} [CommRing R]
variable {I : Ideal R} {c : R}
namespace GlobalTheory.CompanionTheory.AlmostFinite
namespace BS
theorem _root_.solution (hI : I.IsPrime) (hc : c ∉ I)
    (hv : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    (hs : ∀ x : R, (∀ n : ℕ, x ∈ Ideal.span {c ^ n} ⊔ I) → x ∈ I) (a : ℕ) :
    ∀ (M : Type w) [AddCommGroup M] [Module R M], (∀ i ∈ I, ∀ x : M, i • x = 0) →
      ∀ g : Fin a → M, Submodule.span R (Set.range g) = ⊤ → BS c M := by
  induction a with
  | zero =>
    intro M _ _ _ g hg
    refine BS.of_pow 0 (fun x => ?_)
    have hx : x ∈ Submodule.span R (Set.range g) := by rw [hg]; trivial
    have : Set.range g = ∅ := Set.range_eq_empty g
    rw [this, Submodule.span_empty, Submodule.mem_bot] at hx
    simp [hx]
  | succ a ih =>
    intro M _ _ hM g hg
    refine BS.ext (Submodule.span R {g 0}) ?_ ?_
    · refine BS.cyclic hI hc hv hs (fun i hi x => Subtype.ext (by simpa using hM i hi x))
        ⟨g 0, Submodule.mem_span_singleton_self _⟩ (fun x => ?_)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 x.2
      exact ⟨r, Subtype.ext (by simpa using hr.symm)⟩
    · refine ih _ (fun i hi x => ?_) (fun j => Submodule.mkQ _ (g j.succ)) ?_
      · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
        rw [← map_smul, hM i hi y, map_zero]
      · rw [eq_top_iff, ← Submodule.range_mkQ (Submodule.span R {g 0}), LinearMap.range_eq_map,
          ← hg, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · have : Submodule.mkQ (Submodule.span R {g 0}) (g 0) = 0 := by
            exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self (g 0))
          rw [this]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨j, rfl⟩
end BS
end GlobalTheory.CompanionTheory.AlmostFinite
