-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelRankAlgebraic.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:47:08.357097+00:00
-- url     : https://prove2.me/submissions/511574cb-9269-4f6d-95f4-05e5a8f4e63d

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
open scoped TensorProduct
namespace PositivityTheory.Xgn.KernelRankAlgebraic
theorem _root_.solution {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] (m : Ideal A) (hm : m.IsMaximal) :
    ∃ χ : A →ₐ[k] k, RingHom.ker χ = m := by
  haveI : IsDomain (A ⧸ m) := Ideal.Quotient.isDomain m
  haveI : Module.Finite k (A ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k m).toLinearMap Ideal.Quotient.mk_surjective
  have hb : Function.Bijective (algebraMap k (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] (A ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m)) hb
  refine ⟨(e.symm : (A ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext a
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  exact e.symm.map_eq_zero_iff
end PositivityTheory.Xgn.KernelRankAlgebraic
