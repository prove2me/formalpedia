-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbElem.IwahoriLDU.uni_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:41:53.373461+00:00
-- url     : https://prove2.me/submissions/3d7212fe-478e-4aeb-b130-8a1274a4758e

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Definitions.hex_02.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowUnifLeOne
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_stdBlocks_ones


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial (stdBlocks_ones)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
theorem _root_.solution {N : ℕ} {R : Fin N → Fin N → Prop} (hR : ∀ i, ¬ R i i) (m : ℕ) :
    Uni R m (1 : Matrix (Fin N) (Fin N) k) := by
  refine ⟨fun i j h => ?_, fun i => Matrix.one_apply_eq i, fun i j h => ?_⟩
  · exact Matrix.one_apply_ne fun e => hR j (e ▸ h)
  · rw [Matrix.one_apply_ne h, map_zero]
    exact zero_le'
end GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
