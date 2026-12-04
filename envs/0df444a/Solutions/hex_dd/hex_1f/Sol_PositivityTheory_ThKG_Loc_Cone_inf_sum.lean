-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.inf_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:18:55.467884+00:00
-- url     : https://prove2.me/submissions/a078bad9-a638-44ca-bbaa-8558fc3e9772

import Definitions.hex_f2.hex_ea.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ContinuousFc
import Definitions.hex_5a.hex_9f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubLoc
import Theorems.hex_4b.hex_d6.Thm_GlobalTheory_Doubling_norm_npow
import Theorems.hex_d5.hex_2b.Thm_GlobalTheory_Doubling_npow_ne_zero
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_LFun_norm_npow
import Theorems.hex_96.hex_74.Thm_PositivityTheory_ThKG_Loc_Cone_inf_ew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub
open GlobalTheory.Doubling hiding npow norm_npow npow_ne_zero
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc id_lc id_sc id_borel
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (W : Finset (HeightOneSpectrum (𝓞 E))) {c : AE F E} (h0 : infTens F E c = 0) :
    infTens F E (∑ w ∈ W, ew F w + c) = 0 := by
  rw [map_add, h0, add_zero, map_sum, Finset.sum_eq_zero fun w _ => inf_ew w]
end PositivityTheory.ThKG.Loc.Cone
