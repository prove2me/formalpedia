-- Prove2me | solution 1 for GlobalTheory.HeckeSplitRow.heckeCharTie_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:59.645099+00:00
-- url     : https://prove2.me/submissions/5612ab4b-8e6f-490d-adba-781e4dfbf91e

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AgreementAtAlmostAllSplitPrimes
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharCmEqOneOfTrivialDegreeOneStatement
import Definitions.hex_21.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EventuallyResidueDegreeOnePrimeMovedByGaloisStatement
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharEqOfSplitOfTied
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitRow
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host
namespace GlobalTheory.HeckeSplitRow
theorem _root_.solution {D : D7} {C : CharFrame D} {nch : NChoice D} {Tp : TupTied D C nch}
    (T : NCharTied D C nch Tp) : HeckeCharTie D.nd D.naut :=
  ⟨fun π => (T.e1 π).1, fun _ _ h => T.e1.injective (Subtype.ext h), T.unr_iff, T.frob⟩
end GlobalTheory.HeckeSplitRow
