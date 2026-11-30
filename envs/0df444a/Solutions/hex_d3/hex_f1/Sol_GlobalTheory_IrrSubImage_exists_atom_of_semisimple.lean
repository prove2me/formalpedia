-- Prove2me | solution 1 for GlobalTheory.IrrSubImage.exists_atom_of_semisimple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:28.126577+00:00
-- url     : https://prove2.me/submissions/b1ec71fb-9ea3-4800-8a8c-63db081fe909

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]
namespace GlobalTheory.IrrSubImage
theorem _root_.solution {ρ : Representation k H V} {η : Representation k H Y}
    {τ : Representation k H Q} (hss : τ.IsSemisimpleRepresentation) (F : ρ.IntertwiningMap η)
    (q : ρ.IntertwiningMap τ) (hker : ∀ x, q x = 0 → F x = 0) (hF : F ≠ 0) :
    ∃ A : Subrepresentation τ, IsAtom A ∧ ∃ x₀, q x₀ ∈ A.toSubmodule ∧ F x₀ ≠ 0 := by
  by_contra hno
  push_neg at hno
  haveI : IsSemisimpleModule (MonoidAlgebra k H) τ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule τ).1 hss
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := τ)
  let B : Subrepresentation τ := ⟨(LinearMap.ker F.toLinearMap).map q.toLinearMap, by
    rintro g _ ⟨x, hx, rfl⟩
    refine ⟨ρ g x, ?_, q.isIntertwining _ _ g x⟩
    show F (ρ g x) = 0
    rw [F.isIntertwining]
    have hx' : F x = 0 := hx
    rw [hx', map_zero]⟩
  have hRB : q.range ≤ B := by
    rw [← e.le_iff_le, ← IsSemisimpleModule.sSup_simples_le (e q.range)]
    refine sSup_le ?_
    rintro m ⟨hm, hmle⟩
    have hm' : IsAtom m := (isSimpleModule_iff_isAtom).1 hm
    rw [← e.apply_symm_apply m] at hm' hmle ⊢
    rw [e.isAtom_iff] at hm'
    rw [e.le_iff_le] at hmle ⊢
    intro a ha
    obtain ⟨x, rfl⟩ := hmle ha
    exact ⟨x, hno _ hm' x ha, rfl⟩
  apply hF
  ext x
  obtain ⟨y, hy, hyx⟩ := hRB (show q x ∈ q.range from ⟨x, rfl⟩)
  have hy' : F y = 0 := hy
  have hd : F (x - y) = 0 := hker _ (by
    rw [map_sub]; exact sub_eq_zero.2 (by exact hyx.symm))
  rw [map_sub, hy', sub_zero] at hd
  show F x = 0
  exact hd
end GlobalTheory.IrrSubImage
