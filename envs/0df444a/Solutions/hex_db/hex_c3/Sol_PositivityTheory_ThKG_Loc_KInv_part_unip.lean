-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.KInv.part_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:14:45.704228+00:00
-- url     : https://prove2.me/submissions/490e8904-9218-4d13-a063-bdb8984fd680

import Definitions.hex_de.hex_0a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_Lint
import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_0e.hex_4b.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_KAtCompact
import Theorems.hex_fd.hex_fd.Thm_PositivityTheory_ThKG_Loc_KInv_part_vec
import Theorems.hex_c8.hex_b4.Thm_PositivityTheory_ThKCT_Fr_mem_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.KInv
open scoped TensorProduct NNReal ENNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf PositivityTheory.ThKG.Loc.Cone
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
namespace PositivityTheory.ThKG.Loc.KInv
theorem _root_.solution {a : AF F} (ha : a * a = a) {u : UA σ Y.J} (h : u ∈ unip σ Y H) : partU ha u ∈ unip σ Y H := by
  obtain ⟨h1, h2⟩ := Fr.mem_unip.1 h
  refine Fr.mem_unip.2 ⟨by rw [part_vec, h1, ← add_smul, add_sub_cancel, one_smul], fun z => ?_⟩
  obtain ⟨c, hc⟩ := h2 z
  refine ⟨a • c, ?_⟩
  rw [part_vec, hc, smul_add, smul_assoc, sub_smul, one_smul]
  abel
end PositivityTheory.ThKG.Loc.KInv
