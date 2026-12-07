-- Prove2me | solution 2 for GlobalTheory.AutPts.l0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:55.59933+00:00
-- url     : https://prove2.me/submissions/6e8f377e-8c25-4f6c-b8ed-23770ae02163

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_5f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffMonicPolySum
import Definitions.hex_ce.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevelStatement
import Definitions.hex_45.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatumStatement
import Definitions.hex_a7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceOutsideNonHyperspecialOfLocalisationStatement
import Definitions.hex_c2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotypicHeckeOperatorHyperspecialActsByScalarStatement
import Definitions.hex_8f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeMultiplicityEqFinrankJointEigenspaceStatement
import Definitions.hex_27.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankJointEigenspaceCoefficientFieldComplexStatement
import Definitions.hex_f6.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigensystemMultiplicities
import Theorems.hex_09.hex_7f.Thm_GlobalTheory_T_splitPlace_outside_nonHyperspecial_of_localisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AutPts
namespace GlobalTheory.AutPts
theorem _root_.solution : ∀ (D : D7) (cf : CharFrame D) (C : NChoice D) (tp : TupTied D cf C) (Pl : PlSide D) (M : MtFam D) (big : D.what₂.places.Pl → Finset ℂ) (X : LocNd (lay0 D)) (T : LocTw X) (Sp : NdSpec Pl M C big X T) (i : X.nd.Loc) (w : PlE D.host) (s : SplitPlace D.host.E), SplitOut X.nd i w → IsConjPl D.host w s.w → s.v ∉ gPl D ∪ qPl D (tp.tup (D.what₂.muTw (X.nd.w i)) ⟨X.nd.j i - 1, by have := X.nd.j_range i; omega⟩) := GlobalTheory.T.splitPlace_outside_nonHyperspecial_of_localisation
end GlobalTheory.AutPts
