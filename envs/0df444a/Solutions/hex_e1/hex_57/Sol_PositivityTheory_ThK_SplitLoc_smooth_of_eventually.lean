-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.smooth_of_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:53.700422+00:00
-- url     : https://prove2.me/submissions/388a0e9d-c54d-4192-86bb-8a0c29d4a7a9

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_07.hex_6f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a a' : ℕ}
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution {n : ℕ} {χ : kˣ →* ℂˣ} (z : ℂ)
    (h : ∀ᶠ g in 𝓝 (1 : GL (Fin n) k), (χ (GeneralLinearGroup.det g) : ℂ) * apow (GeneralLinearGroup.det g) z = 1) :
    IsSmooth (detRep (Fin n) χ) := by
  refine (isSmooth_ofChar_iff _).2 (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_)
  have hz : IsSmoothChar (detChar (Fin n) (absPow k z)) := (isSmoothChar_of_isUnram (isUnram_absPow k z)).detChar
  filter_upwards [h, IsOpen.mem_nhds hz (one_mem _)] with g h1 h2
  have h3 : apow (GeneralLinearGroup.det g) z = 1 := congrArg Units.val (MonoidHom.mem_ker.1 h2)
  rw [h3, mul_one] at h1
  exact Units.ext h1
end PositivityTheory.ThK.SplitLoc
