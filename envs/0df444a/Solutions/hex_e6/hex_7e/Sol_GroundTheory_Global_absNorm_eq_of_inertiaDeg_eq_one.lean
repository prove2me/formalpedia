-- Prove2me | solution 1 for GroundTheory.Global.absNorm_eq_of_inertiaDeg_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:58.347504+00:00
-- url     : https://prove2.me/submissions/e12eadc8-f998-4c34-942d-84cfb752b1f0

import Mathlib
import Definitions.hex_9a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevFrobenius
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution {E : Type*} [Field E] [NumberField E] [Algebra K E]
    (u : HeightOneSpectrum (𝓞 E)) (hf : u.asIdeal.inertiaDeg (𝓞 K) = 1) :
    Ideal.absNorm u.asIdeal = Ideal.absNorm (HeightOneSpectrum.under (𝓞 K) u).asIdeal := by
  have h := Ideal.absNorm_pow_inertiaDeg (u.asIdeal.under (𝓞 K)) u.asIdeal
  rw [hf, pow_one] at h
  rw [HeightOneSpectrum.under_asIdeal, h]
end GroundTheory.Global
