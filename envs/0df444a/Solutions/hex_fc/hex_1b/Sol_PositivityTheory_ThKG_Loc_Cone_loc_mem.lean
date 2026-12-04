-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.loc_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:57:29.508492+00:00
-- url     : https://prove2.me/submissions/fc242aaa-3a8b-4c2a-827f-3e44cbee3146

import Definitions.hex_f2.hex_ea.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ContinuousFc
import Definitions.hex_5a.hex_9f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubLoc
import Theorems.hex_91.hex_4d.Thm_PositivityTheory_ThKG_Loc_Cone_mem_part_iff
import Theorems.hex_c8.hex_18.Thm_PositivityTheory_ThKG_Loc_Cone_cw_loc
import Theorems.hex_7a.hex_32.Thm_PositivityTheory_ThKG_Loc_Cone_ew_zero
import Theorems.hex_4b.hex_d6.Thm_GlobalTheory_Doubling_norm_npow
import Theorems.hex_d5.hex_2b.Thm_GlobalTheory_Doubling_npow_ne_zero
import Theorems.hex_24.hex_66.Thm_GlobalTheory_LFun_finSingle_ne
import Theorems.hex_fb.hex_67.Thm_GlobalTheory_LFun_infTens_locIdele
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_LFun_norm_npow
import Theorems.hex_d9.hex_65.Thm_PositivityTheory_ThKG_Loc_Cone_ew_idem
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
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (y : (w.adicCompletion E)ˣ) : locIdele F w y ∈ part PI ⊤ (ew F w) :=
  (mem_part_iff (ew_idem w) (inf_ew w) _).2 ⟨infTens_locIdele w y, fun u hu => by rw [cw_loc, finSingle_ne (ew_zero.1 hu)]⟩
end PositivityTheory.ThKG.Loc.Cone
