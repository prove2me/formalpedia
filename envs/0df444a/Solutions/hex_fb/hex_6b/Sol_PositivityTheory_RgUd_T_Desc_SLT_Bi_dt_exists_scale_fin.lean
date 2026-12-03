-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.dt_exists_scale_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T02:34:56.091157+00:00
-- url     : https://prove2.me/submissions/e81b9c7e-67f8-4e44-b094-17936c04b279

import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Definitions.hex_ae.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_MatIdxB
import Definitions.hex_80.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_DtExistsScaleFin
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5e.hex_52.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_exists_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
theorem _root_.solution {ι : Type*} [Fintype ι] (c : ι → k) :
    ∃ N : ℕ, ∀ i, valuation k (pi k) ^ N * valuation k (c i) ≤ 1 := by
  choose N hN using fun i => exists_scale (c i)
  refine ⟨∑ i, N i, fun i => le_trans ?_ (hN i)⟩
  have h1 : valuation k (pi k) ^ (∑ i, N i) ≤ valuation k (pi k) ^ N i :=
    pow_le_pow_right_of_le_one' (GLnLocal.valuation_uniformizer_lt_one k).le
      (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.mem_univ i))
  exact mul_le_mul_left h1 _
end PositivityTheory.RgUd.T.Desc.SLT.Bi
