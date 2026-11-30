-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_of_mul_8f3e727b0397
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:22:09.881415+00:00
-- url     : https://prove2.me/submissions/c2cd5783-7837-47e2-9476-2b31c02cbb37

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_76.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_add_082a3583d74d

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (S : Type) [CommRing S]
variable {y S}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
theorem _root_.solution {T : Submonoid (MRingOver S ι)} {c : ∀ k, ι k} {e1 e2 : K → ℕ}
    (h1 : MvPolynomial.map (Int.castRingHom S) (cmon c e1) ∈ T)
    (h2 : MvPolynomial.map (Int.castRingHom S) (cmon c e2) ∈ T) :
    MvPolynomial.map (Int.castRingHom S) (cmon c (e1 + e2)) ∈ T := by
  rw [cmon_add, map_mul]
  exact T.mul_mem h1 h2
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
