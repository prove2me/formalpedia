-- Prove2me | solution 2 for GroundTheory.Global.Modulus.mem_coprimeIdeals
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:50:07.370564+00:00
-- url     : https://prove2.me/submissions/2aef307f-b32b-4253-9ff6-9ffd77ab8f7a

import Mathlib
import Definitions.hex_43.hex_d1.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClass
import Definitions.hex_31.hex_2c.Def_GroundTheory_GlobalFields_Adele_WeakApproxUnits
import Definitions.hex_17.hex_77.Def_GroundTheory_GlobalFields_ClassFieldConsequences_IdealRayClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
  FractionalIdeal Function
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)
theorem solution {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
    I ∈ 𝔪.coprimeIdeals ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.ideal →
      count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0 := by 
  exact Iff.rfl
