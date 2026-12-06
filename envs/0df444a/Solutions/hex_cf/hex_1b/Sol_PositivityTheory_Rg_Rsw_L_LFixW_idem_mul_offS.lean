-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.idem_mul_offS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:06:44.424482+00:00
-- url     : https://prove2.me/submissions/f2472a54-1f61-460c-aabe-8e1d78cfd169

import Definitions.hex_b8.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWD
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_e4.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWA
import Theorems.hex_c0.hex_41.Thm_PositivityTheory_Rg_Rsw_L_LFixW_idem_out
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_81.hex_04.Thm_PositivityTheory_Rg_Rsw_L_LIdemEx_ae_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix TensorProduct
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU
  GlobalTheory.MixModel GlobalTheory.StdUnn Filter MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
variable {D : D7} {S : Finset (Pl D)} {e : AE D} {a b : ℕ}
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution (he : IsIdem S e) {z : AE D} (hz : OffS S z) : e * z = 0 := by
  refine LIdemEx.ae_ext _ _ (fun w => ?_) (fun v => ?_)
  · rw [map_mul, hz.1 w, mul_zero, map_zero]
  · rw [map_mul, map_zero]
    by_cases hv : v ∈ S
    · rw [hz.2.1 v hv, mul_zero]
    · rw [idem_out he hv, zero_mul]
end PositivityTheory.Rg.Rsw.L.LFixW
