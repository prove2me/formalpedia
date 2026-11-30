-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_neg_one_mul_mem_locPart_9f4846fb45f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:19:57.006389+00:00
-- url     : https://prove2.me/submissions/9a48fd2d-85ae-44da-aa1b-546418a30121

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
import Theorems.hex_40.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_ring_neg_one_mul_ed8e1b1107c0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)} {R : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
theorem _root_.solution {T : Submonoid (MRingOver S ι)} {c : K → ℤ}
    {x : LocalizedModule T (MRingOver S ι ⧸ V)} (hx : x ∈ KH.locPart ι (KH.quotPart S V) T c) :
    (-1 : LocalizedModule T (MRingOver S ι ⧸ V)) * x ∈ KH.locPart ι (KH.quotPart S V) T c := by
  have e : (-1 : LocalizedModule T (MRingOver S ι ⧸ V)) * x = -x := ring_neg_one_mul x
  rw [e]; exact neg_mem hx
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
