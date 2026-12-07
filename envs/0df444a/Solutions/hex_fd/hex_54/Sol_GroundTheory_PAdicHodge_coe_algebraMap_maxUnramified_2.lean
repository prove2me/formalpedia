-- Prove2me | solution 2 for GroundTheory.PAdicHodge.coe_algebraMap_maxUnramified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:02.083511+00:00
-- url     : https://prove2.me/submissions/fa40fea1-f99c-4c5a-adc8-5e836bf41b9c

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
theorem solution (k : maxUnramified p K) :
    ((algebraMap (maxUnramified p K) K k : K) : PadicAlgCl p) = k := by 
  rfl
