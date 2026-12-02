-- Prove2me | solution 1 for P2M_GlobalTheory_T_lenMod_span_sUnion_le_of_directed__34dbd2e41cc3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:13:36.569147+00:00
-- url     : https://prove2.me/submissions/66c8a0fe-a669-4dae-8a68-d3c28219f93a

import Mathlib
import Definitions.hex_cf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModSpanSUnionLeOfDirected
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_d7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModSpanSUnionLeOfDirectedStatement
import Theorems.hex_e9.hex_93.Thm_GlobalTheory_Pass_LocDirect_lenMod_span_sUnion_le_of_directed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] (S : Set (Set M)) (H : Submodule O M) (N : ℕ∞), (∀ A ∈ S, ∀ B ∈ S, ∃ C ∈ S, A ⊆ C ∧ B ⊆ C) → (∀ A ∈ S, BlochKatoDuality.lenMod (Submodule.span O A) H ≤ N) → BlochKatoDuality.lenMod (Submodule.span O (⋃₀ S)) H ≤ N := by
  first | exact @GlobalTheory.Pass.LocDirect.lenMod_span_sUnion_le_of_directed | exact GlobalTheory.Pass.LocDirect.lenMod_span_sUnion_le_of_directed | (intros; apply GlobalTheory.Pass.LocDirect.lenMod_span_sUnion_le_of_directed <;> assumption)
end _root_.GlobalTheory.T
