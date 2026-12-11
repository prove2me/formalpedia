-- Prove2me | solution 1 for GlobalTheory.SplitProj.cpt_eq_adAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:26.159922+00:00
-- url     : https://prove2.me/submissions/11920ec5-f103-4ebe-83a5-3832cdca3aca

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_f4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtToEAfOfIsIdemSum
import Definitions.hex_ba.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinnedLocalGroupsHaveLevel
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharTrivialOnIdempotentIntegralUnits
import Definitions.hex_07.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReduction
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceProjectionEqOfPrimeComponentEq
import Theorems.hex_17.hex_ae.Thm_GlobalTheory_SplitProj_toAd_eq_afIso
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.SplitProj
open Formalism.IndefR.Datum Formalism.L2.Theta
variable {D : Formalism.BasicNotions.D7}
namespace GlobalTheory.SplitProj
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 D.host.E)) (w : GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices.Ef D) :
    GlobalTheory.StdFrames.cpt Q w = GlobalTheory.Mem.Col2.adAt D.host.F Q w := by
  show Formalism.UG.evalV D.host.E Q (GlobalTheory.StdFrames.toAd D w) = Formalism.UG.evalV D.host.E Q (GlobalTheory.Mem.Col2.afIso D.host.F D.host.E w)
  rw [toAd_eq_afIso]
end GlobalTheory.SplitProj
