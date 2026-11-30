-- Prove2me | solution 1 for GlobalTheory.T.strictly_dominant_hecke_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:15:30.960736+00:00
-- url     : https://prove2.me/submissions/681560e6-c6f8-4b6f-94bc-507c81b215d7

import Mathlib
import Definitions.hex_ce.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantHeckeKernel
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_89.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantHeckeKernelStatement
import Theorems.hex_29.hex_08.Thm_GlobalTheory_CompanionTheory_Lbc_heckeOp_nilpotent_on_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (J : Subgroup (GL (Fin N) k)), IsOpen (J : Set (GL (Fin N) k)) → IsCompact (J : Set (GL (Fin N) k)) → HasIwahoriFact k N J d hd → (∀ a, 0 < d a) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ t : Levi k (Bl d), IsStrictlyDominant k N J d hd t → ∀ T : Module.End ℂ (fixed π J), IsHeckeOp π J (leviEmb k (stdBlocks d hd) t) T → ∀ v : fixed π J, (Submodule.Quotient.mk (v : V) : Jacquet π (unipRad k (stdBlocks d hd))) = 0 → ∃ r : ℕ, (T ^ r) v = 0 := by
  first | exact @GlobalTheory.CompanionTheory.Lbc.heckeOp_nilpotent_on_ker | exact GlobalTheory.CompanionTheory.Lbc.heckeOp_nilpotent_on_ker | (intros; apply GlobalTheory.CompanionTheory.Lbc.heckeOp_nilpotent_on_ker <;> assumption)
end _root_.GlobalTheory.T
