-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.md_lam_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:08.803331+00:00
-- url     : https://prove2.me/submissions/b0ea0a2b-32b7-457b-84f6-55c78ac3ea0c

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
import Theorems.hex_7b.hex_c0.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_sDegs_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R : Type} [CommRing R] {ι ι' : Type} {n : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution [Fintype ι] [NeZero n] (LL : Letters ι) (S : Set ι) (G : MvPolynomial (ι × Fin n) R) (d : ι → ℕ) :
    lam1S LL S (multidegreeComponent d G) ≤ lam1S LL S G := Finset.sup_mono (md_sDegs_comp LL S _ G d)
end Formalism.MainNotions.G.symbolGeneratorData
