-- Prove2me | solution 1 for GlobalTheory.T.whittaker_subquotient_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:53:38.99753+00:00
-- url     : https://prove2.me/submissions/7dc8f94f-aacb-4297-9586-e6eef14c40d1

import Mathlib
import Definitions.hex_f4.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSubquotientEquiv
import Definitions.hex_47.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitImgMono
import Definitions.hex_ea.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTwoBlockIntertwinersSpanStatement
import Definitions.hex_86.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSubquotientEquivStatement
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_8f.hex_18.Thm_GlobalTheory_CompanionTheory_BZNuPair_WhitCover_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.BZNuPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (d : Fin 2 → ℕ) (Y : Type) [AddCommGroup Y] [Module ℂ Y]
    (J : Representation ℂ (Levi k fun a => Fin (d a)) Y) (T T' : Subrepresentation J) (X : Fin 2 → Type)
    [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)] (ρ : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)),
    T' ≤ T → (subQuot T T').Equiv (piTensor ρ) →
    ⨆ f : (ρ 0).IntertwiningMap (subQuot (whitImg ψ d J T) (whitImg ψ d J T')), LinearMap.range f.toLinearMap = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.BZNuPair.WhitCover.main | exact GlobalTheory.CompanionTheory.BZNuPair.WhitCover.main | (intros; apply GlobalTheory.CompanionTheory.BZNuPair.WhitCover.main <;> assumption)
end _root_.GlobalTheory.T
