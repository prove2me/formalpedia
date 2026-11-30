-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.spec_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:01:44.223583+00:00
-- url     : https://prove2.me/submissions/f0be092d-3eff-40b2-8b8b-c6ef633f8539

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {A : Type} [CommRing A] [Algebra O A] (b g : Matrix (Fin n) (Fin n) A)
    (hb : ∀ i, IsUnit (b i i)) (hg : IsUnit g.det) (q : MvPolynomial (UV n) O) :
    spec O n b g hb hg (algebraMap (MvPolynomial (UV n) O) (UA O n) q) = aeval (pt n b g) q :=
  specR_alg O n b g hb hg q
end Formalism.MainNotions.G.CountingStatementReduction
