-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob___bf60af1ddbbd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:35:21.497993+00:00
-- url     : https://prove2.me/submissions/d86ac217-a33c-49ea-904b-f92d9655e3d7

import Mathlib
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_c2.hex_81.Def_GroundTheory_PAdicHodge_ExtRobbaLift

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing
open GroundTheory.PAdicHodge.ExtRobba
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable (σ : K →+* K) (hσn : ∀ x, ‖σ x‖ = ‖x‖)
variable (a : ℕ) (hσr : ∀ x : K, ‖x‖ ≤ 1 → ‖σ x - x ^ p ^ a‖ < 1)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L) (hι : ∀ a, ‖ι a‖ ≤ 1)
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (x : Gamma p ι) :
    (gammaTeichFrob p σ hσn a hσr hϖ ι hι).φ x =
      gammaPhi p ι a (intFrob σ hσn) (residue_intFrob p σ hσn a hσr) x := rfl
end GroundTheory.PAdicHodge.ExtRobba
