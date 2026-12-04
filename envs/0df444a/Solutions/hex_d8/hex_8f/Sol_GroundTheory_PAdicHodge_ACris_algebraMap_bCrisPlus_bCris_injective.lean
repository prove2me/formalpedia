-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.algebraMap_bCrisPlus_bCris_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:52:17.78856+00:00
-- url     : https://prove2.me/submissions/0141bd81-9993-4f80-b5c8-03a13b648215

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective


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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
include hζ
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution :
    Function.Injective (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε)) := fun a b h =>
  iotaPlus_injective (K := ℂ_[p]) (p := p) (IsFractionRing.injective 𝔹 𝔹dR
    ((iotaB_algebraMap hε hζ a).symm.trans ((congrArg (iotaB hε hζ) h).trans
      (iotaB_algebraMap hε hζ b))))
end GroundTheory.PAdicHodge.ACris
