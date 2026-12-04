-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealHCLv.RU_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:04:35.038495+00:00
-- url     : https://prove2.me/submissions/b7891639-f615-4d86-b30f-304367956967

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Definitions.hex_a2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdFamL
import Definitions.hex_cb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraDecompositionLevi
import Theorems.hex_3b.hex_28.Thm_GlobalTheory_CompanionTheory_RealHCLv_piV_true
import Theorems.hex_bb.hex_ca.Thm_GlobalTheory_CompanionTheory_RealHCLv_piV_false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealHCLv
open PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RealHCLv
theorem _root_.solution {E1 E2 : Fin n → Fin n → Module.End ℂ V} (lev : Fin n → ℕ) (h : IsPairA E1 E2) (x : V) :
    RU lev (EU (n := n) true) (EU false) ≤ (RU lev E1 E2).comap (piV h x) := by
  refine Submodule.span_le.2 ?_
  rintro y ⟨a, b, v, hab, rfl | rfl⟩
  · show piV h x (EU true a b v) ∈ RU lev E1 E2
    rw [piV_true]; exact left_mem lev E1 E2 hab _
  · show piV h x (EU false a b v) ∈ RU lev E1 E2
    rw [piV_false]; exact right_mem lev E1 E2 hab _
end GlobalTheory.CompanionTheory.RealHCLv
