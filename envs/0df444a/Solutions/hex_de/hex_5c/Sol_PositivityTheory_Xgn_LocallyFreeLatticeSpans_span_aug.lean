-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.span_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:37:52.064139+00:00
-- url     : https://prove2.me/submissions/5728d463-8a53-4d7d-9e48-6aa775e60287

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_f6.hex_a0.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_aug_apply
import Theorems.hex_12.hex_d7.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_map_mem
import Theorems.hex_91.hex_88.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc
namespace PositivityTheory.Xgn.LocallyFreeLatticeSpans
theorem _root_.solution {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o C] [Algebra Ω C]
    (RC : Subalgebra o C) {ι : Type} (x₀ : ι) (M : AddSubgroup (ι → Ω))
    (hM : ∀ g ∈ M, aug Ω x₀ g ∈ M) (x : ι → C) :
    x ∈ spanOver RC (bcMap Ω C ι '' {g | g ∈ M ∧ g x₀ = 0}) ↔
      x ∈ spanOver RC (bcMap Ω C ι '' M) ∧ x x₀ = 0 := by
  constructor
  · intro hx
    refine ⟨map_mem LinearMap.id ?_ hx, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact mem_span ⟨v, hv.1, rfl⟩
    · induction hx using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨c, -, _, ⟨v, hv, rfl⟩, rfl⟩ := hy
        change c * algebraMap Ω C (v x₀) = 0
        rw [hv.2, map_zero, mul_zero]
      | zero => rfl
      | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
      | neg x _ hx => rw [Pi.neg_apply, hx, neg_zero]
  · rintro ⟨hx, h0⟩
    have := map_mem (aug C x₀) (S' := bcMap Ω C ι '' {g | g ∈ M ∧ g x₀ = 0}) ?_ hx
    · simpa [aug_apply, h0] using this
    rintro _ ⟨v, hv, rfl⟩
    refine mem_span ⟨aug Ω x₀ v, ⟨hM v hv, by simp [aug_apply]⟩, ?_⟩
    funext j
    simp [aug_apply, bcMap, Algebra.algebraMap_eq_smul_one, sub_smul]
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
