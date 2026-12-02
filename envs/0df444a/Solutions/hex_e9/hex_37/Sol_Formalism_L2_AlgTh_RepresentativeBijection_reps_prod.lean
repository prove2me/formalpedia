-- Prove2me | solution 1 for Formalism.L2.AlgTh.RepresentativeBijection.reps_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:50:00.377072+00:00
-- url     : https://prove2.me/submissions/c6d815b1-5d4f-48f0-b2ef-0c2a2384cdb4

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Theorems.hex_42.hex_47.Thm_Formalism_L2_AlgTh_RepresentativeBijection_sl_sub
import Theorems.hex_17.hex_f5.Thm_Formalism_L2_AlgTh_RepresentativeBijection_asm_injective
import Theorems.hex_ea.hex_1b.Thm_Formalism_L2_AlgTh_RepresentativeBijection_mem_prodSub
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsReps IsSemiChar imgLat Th alphaQ qOf opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData prodFn)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.RepresentativeBijection
variable {M M' I : Type} [Fintype M] [Fintype M'] [Fintype I] (e : M' ≃ M × I)
variable [DecidableEq I]
namespace Formalism.L2.AlgTh.RepresentativeBijection
theorem _root_.solution {A B : AddSubgroup (M → ℂ)} {S : Finset (M → ℂ)} (hS : IsReps A B S) :
    ∃ S' : Finset (M' → ℂ), IsReps (prodSub e A) (prodSub e B) S' ∧ S'.card = S.card ^ Fintype.card I ∧
      ∀ G : (M' → ℂ) → ℂ, ∑ x ∈ S', G x = ∑ f ∈ Fintype.piFinset (fun _ : I => S), G (asm e f) := by
  classical
  have h1 := hS.1
  have h2 := hS.2.1
  have h3 := hS.2.2
  refine ⟨(Fintype.piFinset fun _ : I => S).image (asm e), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
    rw [Fintype.mem_piFinset] at hf
    refine (mem_prodSub e B _).2 fun i => ?_
    rw [sl_asm]
    exact h1 _ (hf i)
  · intro x hx y hy hxy
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
    rw [Fintype.mem_piFinset] at hf hg
    have hfg : f = g := by
      funext i
      have := (mem_prodSub e A _).1 hxy i
      rw [sl_sub, sl_asm, sl_asm] at this
      exact h2 _ (hf i) _ (hg i) this
    rw [hfg]
  · intro y hy
    have : ∀ i, ∃ x ∈ S, sl e i y - x ∈ A := fun i => h3 _ ((mem_prodSub e B y).1 hy i)
    choose f hfS hfA using this
    refine ⟨asm e f, Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 hfS, rfl⟩, ?_⟩
    refine (mem_prodSub e A _).2 fun i => ?_
    rw [sl_sub, sl_asm]
    exact hfA i
  · rw [Finset.card_image_of_injective _ (asm_injective e), Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ]
  · intro G
    rw [Finset.sum_image fun x _ y _ h => asm_injective e h]
end Formalism.L2.AlgTh.RepresentativeBijection
