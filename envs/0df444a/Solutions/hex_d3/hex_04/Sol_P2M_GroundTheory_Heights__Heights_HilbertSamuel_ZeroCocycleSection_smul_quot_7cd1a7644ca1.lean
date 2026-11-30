-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_smul_quot_7cd1a7644ca1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:53:02.140859+00:00
-- url     : https://prove2.me/submissions/ea53c6ac-1272-41f9-a8e5-5141d5db580e

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {S : Type} [CommRing S] {V : Ideal (MRingOver S ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
theorem _root_.solution (r : MRingOver S ι) (a : MRingOver S ι ⧸ V) : r • a = Ideal.Quotient.mk V r * a :=
  Algebra.smul_def r a
end GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
