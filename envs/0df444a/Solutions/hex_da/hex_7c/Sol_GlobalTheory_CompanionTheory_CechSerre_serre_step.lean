-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.serre_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:39:59.404563+00:00
-- url     : https://prove2.me/submissions/cdcd5b85-8833-4e2b-bb81-d51e744dd5b9

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_93.hex_99.Thm_GlobalTheory_CompanionTheory_CechSerre_serre_of_injective
import Theorems.hex_c3.hex_65.Thm_GlobalTheory_CompanionTheory_CechSerre_serre_of_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] (𝒮 : Serre.{w} R)
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution {Z H E : Type w} [AddCommGroup Z] [Module R Z] [AddCommGroup H] [Module R H] [AddCommGroup E] [Module R E]
    (c : Z →ₗ[R] H) (ψ : Z →ₗ[R] E) (B : Submodule R H) (hk : ∀ z, ψ z = 0 → c z ∈ B)
    (hB : 𝒮.P B) (hE : 𝒮.P E) : 𝒮.P (LinearMap.range c) := by
  set B' : Submodule R (LinearMap.range c) := B.comap (LinearMap.range c).subtype with hB'
  have h1 : 𝒮.P B' := by
    refine serre_of_injective 𝒮 (f := (((LinearMap.range c).subtype.comp B'.subtype).codRestrict B fun x => x.2)) ?_ hB
    intro x y h
    have h' : ((x.1 : LinearMap.range c) : H) = y.1 := congrArg (fun t : B => (t : H)) h
    exact Subtype.ext (Subtype.ext h')
  have h2 : 𝒮.P (Z ⧸ LinearMap.ker ψ) :=
    serre_of_injective 𝒮 ((LinearMap.ker ψ).liftQ ψ le_rfl)
      (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) hE
  have h3 : 𝒮.P (LinearMap.range c ⧸ B') := by
    refine serre_of_surjective 𝒮 ((LinearMap.ker ψ).liftQ (B'.mkQ.comp c.rangeRestrict) ?_) ?_ h2
    · intro z hz
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hk z hz
    · intro x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨z, hz⟩ := c.surjective_rangeRestrict y
      exact ⟨Submodule.Quotient.mk z, by simp [hz]⟩
  refine 𝒮.mid B' _ _ B'.subtype B'.mkQ ?_ h1 h3
  exact LinearMap.exact_subtype_mkQ B'
end GlobalTheory.CompanionTheory.CechSerre
