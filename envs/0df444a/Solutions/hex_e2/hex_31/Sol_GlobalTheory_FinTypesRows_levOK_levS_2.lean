-- Prove2me | solution 2 for GlobalTheory.FinTypesRows.levOK_levS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:20:58.083909+00:00
-- url     : https://prove2.me/submissions/a8ac06b9-1d7f-48ab-a5b6-e4b76080b9a2

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_93.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PostOnMemGoodPart
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_cd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisationPrincipalLevelEqCoreLevelOpen
import Definitions.hex_8b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCongruenceConjContainsCongruenceStatement
import Definitions.hex_17.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruenceStatement
import Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongruenceLevelContainedStatement
import Definitions.hex_fb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeCongruenceInLevelCharacterOneStatement
import Definitions.hex_af.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurPairingInvariantUnderStandardGroupStatement
import Definitions.hex_67.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicPartsStatement
import Definitions.hex_e1.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelVectorSumOfIsotypicPiecesStatement
import Definitions.hex_53.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFiniteTypesIsotypicPartsSpanOrthogonal
import Theorems.hex_42.hex_63.Thm_GlobalTheory_T_exists_congruence_level_maps_into_lattice_congruence
import Theorems.hex_ca.hex_65.Thm_GlobalTheory_T_exists_lattice_congruence_in_level_character_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.FinTypesRows
namespace GlobalTheory.FinTypesRows
theorem _root_.solution {D : D7} {V : HSp D} {n : ℕ} (P : principalLevelFrame.RowPsi V n) {hF : D.host.F = maximalRealSubfield D.host.E}
    (hP : StdFrame hF P) (β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) :
    principalLevelFrame.LevOK P (levS V β L) (levChi V β L) := by
  obtain ⟨N, hN, h⟩ := GlobalTheory.T.exists_lattice_congruence_in_level_character_one D V β L
  obtain ⟨N', hN', h'⟩ := GlobalTheory.T.exists_congruence_level_maps_into_lattice_congruence D V n P hF hP N hN
  exact ⟨N', hN', fun κ hκ => h _ (P.into κ) (h' κ hκ)⟩
end GlobalTheory.FinTypesRows
