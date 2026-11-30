-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatGlue.exists_open_avoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:40:34.629928+00:00
-- url     : https://prove2.me/submissions/ea38bd72-a9b9-49c0-befa-2b82ca44f54b

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes
import Theorems.hex_be.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_regAt_unitAt_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatGlue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.LatGlue
theorem _root_.solution (P : Finset ℕ) (p : Cpt ξ) (h : ∀ n ∈ P, ¬ InFibre ξ n p) :
    ∃ U : X.Opens, p.1 ∈ U ∧ ∀ q : Cpt ξ, q.1 ∈ U → ∀ n ∈ P, ¬ InFibre ξ n q := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨⊤, trivial, fun _ _ _ hn => absurd hn (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨U, hU, HU⟩ := ih fun n hn => h n (Finset.mem_insert_of_mem hn)
    obtain ⟨U', hU', HU'⟩ := (regAt_unitAt_open X Ω ξ p (a : Ω)).2
      (not_not.1 (h a (Finset.mem_insert_self a s)))
    refine ⟨U ⊓ U', ⟨hU, hU'⟩, fun q hq n hn => ?_⟩
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact not_not.2 (HU' q hq.2)
    · exact HU q hq.1 n hn
end GlobalTheory.CompanionTheory.Ar.LatGlue
