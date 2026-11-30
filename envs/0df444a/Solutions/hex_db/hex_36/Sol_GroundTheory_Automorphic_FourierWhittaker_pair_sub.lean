-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.pair_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:07:09.165999+00:00
-- url     : https://prove2.me/submissions/7e8c4d29-dfa4-496e-82d9-515ca132800a

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Theorems.hex_ec.hex_70.Thm_GroundTheory_Automorphic_FourierWhittaker_pair_add
import Theorems.hex_88.hex_19.Thm_GroundTheory_Automorphic_FourierWhittaker_pair_neg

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
theorem _root_.solution (ξ : ι → K) (x y : ι → 𝔸[K]) : pair ξ (x - y) = pair ξ x - pair ξ y := by
  rw [sub_eq_add_neg, pair_add, pair_neg, ← sub_eq_add_neg]
end GroundTheory.Automorphic.FourierWhittaker
