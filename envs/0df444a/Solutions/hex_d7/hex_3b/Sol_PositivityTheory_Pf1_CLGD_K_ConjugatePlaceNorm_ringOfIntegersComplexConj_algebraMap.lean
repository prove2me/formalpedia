-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm.ringOfIntegersComplexConj_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:15:33.662397+00:00
-- url     : https://prove2.me/submissions/ad31753c-eba7-416e-99f9-3d7206babca2

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_67.hex_84.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CsdIff
import Definitions.hex_92.hex_a7.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ThetaTwPf
import Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_94.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_ConjugatePlaceNorm
import Theorems.hex_d3.hex_cb.Thm_PositivityTheory_Pf1_CLGD_K_ConjugatePlaceNorm_complexConj_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
theorem _root_.solution {E M : Type} [Field E] [NumberField E] [IsCMField E] [Field M]
    [NumberField M] [IsCMField M] [Algebra E M] (x : 𝓞 E) :
    IsCMField.ringOfIntegersComplexConj M (algebraMap (𝓞 E) (𝓞 M) x) =
      algebraMap (𝓞 E) (𝓞 M) (IsCMField.ringOfIntegersComplexConj E x) := by
  apply RingOfIntegers.ext
  rw [IsCMField.coe_ringOfIntegersComplexConj]
  show IsCMField.complexConj M (algebraMap E M (x : E)) = algebraMap E M ((IsCMField.ringOfIntegersComplexConj E x : 𝓞 E) : E)
  rw [IsCMField.coe_ringOfIntegersComplexConj, complexConj_algebraMap]
end PositivityTheory.Pf1.CLGD.K.ConjugatePlaceNorm
