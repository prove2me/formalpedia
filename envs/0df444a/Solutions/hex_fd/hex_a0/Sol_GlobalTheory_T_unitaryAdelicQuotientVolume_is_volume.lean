-- Prove2me | solution 1 for GlobalTheory.T.unitaryAdelicQuotientVolume_is_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:32:51.617051+00:00
-- url     : https://prove2.me/submissions/e07f2618-183d-4fa1-a0cd-341298205b62

import Mathlib
import Definitions.hex_40.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryAdelicQuotientVolumeIsVolume
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_a8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryAdelicQuotientVolumeIsVolumeStatement
import Theorems.hex_f8.hex_e2.Thm_GlobalTheory_Mem_Vol_volIs_trueVol
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (I : Type) [Fintype I] (τ : I → (E →+* ℂ)) (cd : CDHaar) (W : HSpace E), IsCMFam τ → W.SigOK → VolIs cm τ cd W (trueVol cm τ cd W) := by
  first | exact @GlobalTheory.Mem.Vol.volIs_trueVol | exact GlobalTheory.Mem.Vol.volIs_trueVol | (intros; apply GlobalTheory.Mem.Vol.volIs_trueVol <;> assumption)
end _root_.GlobalTheory.T
