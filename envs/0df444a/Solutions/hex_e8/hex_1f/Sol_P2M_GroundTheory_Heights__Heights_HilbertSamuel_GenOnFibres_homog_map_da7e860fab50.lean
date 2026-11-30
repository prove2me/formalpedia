-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_map_da7e860fab50
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:07:59.577407+00:00
-- url     : https://prove2.me/submissions/327f712f-8d96-44fb-9c96-77fce6359d37

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres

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
variable {R : Type} [CommRing R]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
theorem _root_.solution {S : Type} [CommRing S] (φ : R →+* S) {f : MRingOver R ι} {a : K → ℕ}
    (hf : IsMultiHomog f a) : IsMultiHomog (MvPolynomial.map φ f) a :=
  fun m hm k => hf m (MvPolynomial.support_map_subset φ f hm) k
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
