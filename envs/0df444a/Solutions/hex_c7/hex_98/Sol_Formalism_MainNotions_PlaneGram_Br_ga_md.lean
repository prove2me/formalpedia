-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.ga_md
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:54:41.571966+00:00
-- url     : https://prove2.me/submissions/ecc9d570-c042-483e-a30d-ec325519037b

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution (mo : PlaneGramData.TL J Dt.nL r × Fin r →₀ ℕ) :
    (toData Dt).ga (mo.mapDomain (Prod.map (gO Dt) (id : Fin r → Fin r))) = algebraMap O (G.KK O) (Dt.ga mo) := by
  show algebraMap O (G.KK O) (Dt.ga ((mo.mapDomain (Prod.map (gO Dt) (id : Fin r → Fin r))).mapDomain
    (Prod.map (eO Dt).symm id))) = _
  rw [← Finsupp.mapDomain_comp]
  have hc : (Prod.map (eO Dt).symm (id : Fin r → Fin r)) ∘ (Prod.map (gO Dt) id) = id := by
    funext x
    exact Prod.ext ((eO Dt).symm_apply_apply x.1) rfl
  rw [hc, Finsupp.mapDomain_id]
end Formalism.MainNotions.PlaneGram.Br
