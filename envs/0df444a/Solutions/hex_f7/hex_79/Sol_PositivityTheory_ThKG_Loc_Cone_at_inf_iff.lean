-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.at_inf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:13:35.319318+00:00
-- url     : https://prove2.me/submissions/a449f1d4-8e4e-4a60-97dd-356b9e7bd823

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_f7.hex_86.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubGen
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Theorems.hex_7d.hex_66.Thm_PositivityTheory_ThKG_Loc_Cone_real_fst
import Theorems.hex_cd.hex_0e.Thm_PositivityTheory_ThKG_Loc_Cone_mul_real_zero
import Theorems.hex_04.hex_c3.Thm_PositivityTheory_ThKG_Loc_Cone_evI_zero_k
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm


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
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (AF F) M] {z : M} : At (evI F) z ↔ realAd F 1 • z = z := by
  refine ⟨fun h => ?_, fun h u hu => by rw [← h, smul_smul, mul_real_zero (evI_zero_k.1 hu), zero_smul]⟩
  have := h (1 - realAd F 1) (evI_zero_k.2 (show (1 : Ainf F) - (realAd F 1).1 = 0 by rw [real_fst, sub_self]))
  rw [sub_smul, one_smul, sub_eq_zero] at this
  exact this.symm
end PositivityTheory.ThKG.Loc.Cone
