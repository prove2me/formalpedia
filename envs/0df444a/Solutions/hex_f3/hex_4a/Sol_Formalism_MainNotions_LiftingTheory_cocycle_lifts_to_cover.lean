-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.cocycle_lifts_to_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:08.584962+00:00
-- url     : https://prove2.me/submissions/4e150699-b8fe-4744-99f3-2316e57d2d06

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Formalism.CoboundaryTransfers.Base O A} {M : ℕ}
  {D₀ D₁ : Type} [AddCommGroup D₀] [Module A D₀] [Module O D₀] [IsScalarTower O A D₀]
  [AddCommGroup D₁] [Module A D₁] [Module O D₁] [IsScalarTower O A D₁]
  {W₀ : Formalism.CoboundaryTransfers.WachMod B M D₀} {W₁ : Formalism.CoboundaryTransfers.WachMod B M D₁}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : Function.Surjective (fun x : D₀ => B.X • x))
    (y z : lqbD ι) (h : (lqbW ι hX).C1 y z) :
    ∃ y₁ z₁, W₁.C1 y₁ z₁ ∧ (Submodule.Quotient.mk y₁ : lqbD ι) = y ∧
      (Submodule.Quotient.mk z₁ : lqbD ι) = z := by
  obtain ⟨hy, m, hm, hz⟩ := h
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    obtain ⟨n₁, hn₁, hn⟩ := hy
    obtain ⟨m₁, hm₁, rfl⟩ := hm
    have h0 : (Submodule.Quotient.mk (B.Q ^ M • y - n₁) : lqbD ι) = 0 := by
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
      exact sub_eq_zero.2 hn.symm
    obtain ⟨d, hd⟩ := (lqb_mk_eq_zero ι _).1 h0
    obtain ⟨d', hd'⟩ := lqb_Qpow_surj W₀ M d
    have hd'' : B.Q ^ M • d' = d := hd'
    have hy1 : B.Q ^ M • (y - ι.f d') = n₁ := by
      rw [smul_sub, ← map_smul, hd'', hd]; abel
    refine ⟨y - ι.f d', B.X • m₁, ⟨?_, m₁, hm₁, rfl⟩, ?_, ?_⟩
    · change B.Q ^ M • (y - ι.f d') ∈ W₁.N
      rw [hy1]; exact hn₁
    · rw [Submodule.Quotient.mk_sub, (lqb_mk_eq_zero ι _).2 ⟨d', rfl⟩, sub_zero]
    · rw [hz]; rfl
end Formalism.MainNotions.LiftingTheory
