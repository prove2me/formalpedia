-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.locFree_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:53:25.263852+00:00
-- url     : https://prove2.me/submissions/21746d4f-cde9-4af4-ade1-27c3bd7cc5eb

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_49.hex_71.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_mem_std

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
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {V Z : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Z] [Module Ω Z]
namespace PositivityTheory.Xgn.LocallyFreeLatticeSpans
theorem _root_.solution (n : ℕ) : LocFree R n (stdLat R (Fin n)) := by
  refine ⟨fun a ha e he => (mem_std R _).2 fun i => R.mul_mem ha ((mem_std R _).1 he i),
    1, fun _ => 1, fun _ => 1, fun _ => R.one_mem, fun _ => R.one_mem, by simp, fun _ => ?_⟩
  refine ⟨Pi.basisFun Ω (Fin n), (Pi.basisFun Ω (Fin n)).linearIndependent,
    (Pi.basisFun Ω (Fin n)).span_eq, fun e => ?_⟩
  have h : ∀ a : Fin n → Ω, ∑ q, a q • Pi.basisFun Ω (Fin n) q = a := fun a => by
    simpa using (Pi.basisFun Ω (Fin n)).sum_repr a
  simp only [one_pow, one_smul, one_mul, exists_const, h, mem_std]
  exact ⟨fun he => ⟨e, he, rfl⟩, fun ⟨a, ha, he⟩ => he ▸ ha⟩
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
