-- Prove2me | solution 1 for GlobalTheory.MaxCusp.herm_comb_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:19:21.99448+00:00
-- url     : https://prove2.me/submissions/a2a754b6-683b-48ff-838c-6c3f8c51b431

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_37.hex_03.Thm_GlobalTheory_MaxCusp_isIsotropicSub_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
namespace GlobalTheory.MaxCusp
theorem _root_.solution {G : Matrix (Fin r) (Fin r) E} {u : Fin d → Fin r → E}
    (hu : ∀ i k, herm G (u i) (u k) = 0) (a : Fin d → E) :
    herm G (∑ i, a i • u i) (∑ i, a i • u i) = 0 := by
  have hm : ∑ i, a i • u i ∈ Submodule.span E (Set.range u) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine isIsotropicSub_span ?_ _ hm _ hm
  rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
  exact hu i k
end GlobalTheory.MaxCusp
