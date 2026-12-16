-- Prove2me | Theorems.hex_1c.hex_5b.Thm_PositivityTheory_Rg_Rsw_L_ikEq2
-- name    : PositivityTheory.Rg.Rsw.L.ikEq2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:22:33.025974+00:00
-- url     : https://prove2.me/theorems/1c5b34e2-23ee-527b-88d9-f54f9ed58066
-- title:
--   L: ik Eq2
-- statement:
--   The L construction uses the ik Eq2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ProjKComm.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ProjKComm.lean#L97-L103

import Definitions.hex_f5.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIkSch
import Definitions.hex_88.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaMajorantAverageIdentity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumDoubledOfSchrodingerFormulas
import Definitions.hex_de.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactAverageProjectionThetaSchrodingerStatement
import Definitions.hex_c2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaMapSchrodingerPartialIntegralStatement
import Definitions.hex_e3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerThetaEqSchwartzBruhatStatement
import Definitions.hex_7d.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ProjKComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.RegSW GlobalTheory.IkedaK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RegSch (ikS projS Lvl)

theorem PositivityTheory.Rg.Rsw.L.ikEq2 : PositivityTheory.Rg.Rsw.L.IkEq := by sorry
