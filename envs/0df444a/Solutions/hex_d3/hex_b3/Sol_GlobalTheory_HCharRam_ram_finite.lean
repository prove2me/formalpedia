-- Prove2me | solution 1 for GlobalTheory.HCharRam.ram_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:09:18.553198+00:00
-- url     : https://prove2.me/submissions/72926b9d-f4aa-43df-a6fe-202e5f79cb2d

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_51.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorization
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterRamifiedFinite
import Theorems.hex_53.hex_b3.Thm_GlobalTheory_HeckeSplit_eventually_unrAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.HCharRam
namespace GlobalTheory.HCharRam
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (χ : HChar K),
    {w : HeightOneSpectrum (𝓞 K) | ¬ χ.UnrAt w}.Finite := by
  intro K _ _ χ
  exact Filter.eventually_cofinite.1 (GlobalTheory.HeckeSplit.eventually_unrAt χ.1 χ.2.1)
end GlobalTheory.HCharRam
