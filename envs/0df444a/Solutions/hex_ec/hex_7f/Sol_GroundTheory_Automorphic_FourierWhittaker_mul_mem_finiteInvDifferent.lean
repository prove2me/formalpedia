-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.mul_mem_finiteInvDifferent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:03:23.507675+00:00
-- url     : https://prove2.me/submissions/955260a7-af26-45b8-b153-41ec49119d9e

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Theorems.hex_66.hex_a7.Thm_GroundTheory_Global_mul_mem_localInvDifferent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution {a z : FiniteAdeleRing (𝓞 K) K}
    (ha : a ∈ GroundTheory.Global.finiteInvDifferent K) (hz : z ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K) :
    z * a ∈ GroundTheory.Global.finiteInvDifferent K :=
  fun v => GroundTheory.Global.mul_mem_localInvDifferent (hz v) (ha v)
end GroundTheory.Automorphic.FourierWhittaker
