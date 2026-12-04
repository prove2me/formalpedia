-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm.normV_conjSrc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:52:41.242773+00:00
-- url     : https://prove2.me/submissions/74d60dfa-31ea-4900-ac4c-18b46ce0b187

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Definitions.hex_92.hex_a7.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ThetaTwPf
import Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_94.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_ConjugatePlaceNorm
import Theorems.hex_63.hex_8b.Thm_P2M_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_normV_eq_absNorm__8ce1affb834d
import Theorems.hex_2d.hex_02.Thm_GlobalTheory_ThetaSatake_absNorm_cw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
namespace PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
theorem _root_.solution {L : Type} [Field L] [NumberField L] [IsCMField L] (w : HeightOneSpectrum (𝓞 L)) :
    normV (conjSrc (PositivityTheory.NCmp.cc L) w) = normV w := by
  rw [normV_eq_absNorm', normV_eq_absNorm']
  exact GlobalTheory.ThetaSatake.absNorm_cw w
end PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
