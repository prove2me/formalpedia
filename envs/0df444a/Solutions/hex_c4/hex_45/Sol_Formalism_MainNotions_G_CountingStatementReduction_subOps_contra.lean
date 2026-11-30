-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.subOps_contra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:39:42.26349+00:00
-- url     : https://prove2.me/submissions/509604ec-88f2-46ff-9219-20d7c01c4708

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_13.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_fock_form_contravariant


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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] [CharZero K] {N r n : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (Lt : Letters (Fin N)) (S : Set (Fin N)) (φ : Fin n → Fin r) (a b : Fin n)
    (F G : MvPolynomial (Fin N × Fin r) K) :
    fockBilinear K (Fin N × Fin r) (subOps K Lt S φ a b F) G = fockBilinear K (Fin N × Fin r) F (subOps K Lt S φ b a G) :=
  fock_form_contravariant Lt S (φ a) (φ b) F G
end Formalism.MainNotions.G.CountingStatementReduction
