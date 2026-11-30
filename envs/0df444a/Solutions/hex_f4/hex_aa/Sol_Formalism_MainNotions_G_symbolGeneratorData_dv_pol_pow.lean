-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_pol_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:06:26.291048+00:00
-- url     : https://prove2.me/submissions/d39aa2cc-27bc-4198-b664-f17e16dfb425

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_50.hex_61.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_pol_iff
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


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
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (φ : MvPolynomial (ι × Fin n) R) (e : ι → ℕ) (hφ : φ ∈ Pol R n e) (k : ℕ) :
    φ ^ k ∈ Pol R n (k • e) :=
  (dv_pol_iff _ _).2 (((dv_pol_iff _ _).1 hφ).pow k)
end Formalism.MainNotions.G.symbolGeneratorData
