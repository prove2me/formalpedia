-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.BS.of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:03:12.360028+00:00
-- url     : https://prove2.me/submissions/9bad6f68-7d34-4088-a631-de3b09a262f8

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion
import Theorems.hex_54.hex_94.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_of_pow
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_ed.hex_23.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_of_gens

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
theorem _root_.solution (hfg : I.FG) (hI : I.IsPrime) (hc : c ∉ I)
    (hv : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    (hs : ∀ x : R, (∀ n : ℕ, x ∈ Ideal.span {c ^ n} ⊔ I) → x ∈ I) (s : ℕ) :
    ∀ (M : Type w) [AddCommGroup M] [Module R M], Module.Finite R M →
      (∀ r ∈ I ^ s, ∀ x : M, r • x = 0) → BS c M := by
  induction s with
  | zero =>
    intro M _ _ _ hM
    refine BS.of_pow 0 (fun x => ?_)
    simpa using hM 1 (by simp) x
  | succ s ih =>
    intro M _ _ hfin hM
    have hN : (I • (⊤ : Submodule R M)).FG := Submodule.FG.smul hfg Module.Finite.fg_top
    refine BS.ext (I • (⊤ : Submodule R M)) ?_ ?_
    · refine ih _ (Module.Finite.iff_fg.2 hN) (fun r hr x => Subtype.ext ?_)
      obtain ⟨x, hx⟩ := x
      simp only [Submodule.coe_smul, Submodule.coe_zero]
      induction hx using Submodule.smul_induction_on' with
      | smul i hi y _ =>
        rw [smul_smul]
        exact hM _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hr hi) y
      | add x _ y _ hx hy => rw [smul_add, hx, hy, add_zero]
    · obtain ⟨a, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M ⧸ (I • (⊤ : Submodule R M)))
      refine BS.of_gens hI hc hv hs a _ (fun i hi x => ?_) g hg
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.smul_mem_smul hi (Submodule.mem_top (x := y)))
end BS
end GlobalTheory.CompanionTheory.AlmostFinite
