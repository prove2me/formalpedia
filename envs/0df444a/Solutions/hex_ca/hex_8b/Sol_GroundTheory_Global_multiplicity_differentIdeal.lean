-- Prove2me | solution 1 for GroundTheory.Global.multiplicity_differentIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T08:54:24.52721+00:00
-- url     : https://prove2.me/submissions/07b9db9b-106e-43e9-b8d1-0359cd3a9303

import Mathlib
import Definitions.hex_81.hex_98.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminant
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_68.hex_cd.Def_GroundTheory_GlobalFields_CompletionAtPlace_Integers
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Theorems.hex_ed.hex_6a.Thm_GroundTheory_Global_differentIdeal_le_pow_of_le_differentExponent
import Theorems.hex_2a.hex_4f.Thm_GroundTheory_Global_le_differentExponent_of_differentIdeal_le_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel GroundTheory.LocalField
open scoped WithZero
open GroundTheory GroundTheory.Global
open SemiLocal
variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 M)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global
theorem _root_.solution :
    multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 M)) =
      differentExponent (v.adicCompletion K) (w.adicCompletion M) := by
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le]
  refine ⟨differentIdeal_le_pow_of_le_differentExponent v w le_rfl, fun h ↦ ?_⟩
  have := le_differentExponent_of_differentIdeal_le_pow v w h
  omega
end GroundTheory.Global
