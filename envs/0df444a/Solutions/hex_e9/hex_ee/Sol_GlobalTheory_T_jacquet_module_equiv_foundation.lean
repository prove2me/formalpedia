-- Prove2me | solution 1 for GlobalTheory.T.jacquet_module_equiv_foundation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:15:37.814144+00:00
-- url     : https://prove2.me/submissions/cb4a65f4-aff6-446d-a85f-53be1cf37b7a

import Mathlib
import Definitions.hex_34.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleEquivFoundation
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_8e.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleEquivFoundationStatement
import Theorems.hex_a3.hex_1b.Thm_GlobalTheory_CompanionTheory_JacquetDict_jacquet_stdBlocks_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (N : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N), ∃ e : Jacquet π (unipRad k (stdBlocks d hd)) ≃ₗ[ℂ] GroundTheory.Automorphic.Parabolic.JacquetModule k N (Zl.JC.blockIdx d hd) π, (∀ v : V, e (Submodule.Quotient.mk v) = Representation.Coinvariants.mk _ v) ∧ ∀ (g : Levi k (fun a => Fin (d a))) (hg : leviEmb k (stdBlocks d hd) g ∈ GroundTheory.Automorphic.Parabolic.levi k N (Zl.JC.blockIdx d hd)) (x : Jacquet π (unipRad k (stdBlocks d hd))), e (jacU (stdBlocks d hd) π g x) = GroundTheory.Automorphic.Parabolic.jacquetAction k N (Zl.JC.blockIdx d hd) π ⟨_, hg⟩ (e x) := by
  first | exact @GlobalTheory.CompanionTheory.JacquetDict.jacquet_stdBlocks_equiv | exact GlobalTheory.CompanionTheory.JacquetDict.jacquet_stdBlocks_equiv | (intros; apply GlobalTheory.CompanionTheory.JacquetDict.jacquet_stdBlocks_equiv <;> assumption)
end _root_.GlobalTheory.T
