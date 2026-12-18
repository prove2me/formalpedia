-- Prove2me | Theorems.hex_10.hex_60.Thm_UpperTheory_CBC_SatakeConjugationGLMap_normV_conjSrc
-- name    : UpperTheory.CBC.SatakeConjugationGLMap.normV_conjSrc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:03:21.627103+00:00
-- url     : https://prove2.me/theorems/1060ee1e-5de5-5c87-9f2a-5eb7a98bab8f
-- title:
--   Satake Conjugation GLMap: norm V conj Src
-- statement:
--   The Satake Conjugation GLMap construction uses the norm V conj Src property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSatR.lean#L251-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSatR.lean#L251-L255

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsThetaPull
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivOfIsSubquotient
import Definitions.hex_4f.hex_dc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSatR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SatakeConjugationGLMap

theorem UpperTheory.CBC.SatakeConjugationGLMap.normV_conjSrc {M : Type} [Field M] [NumberField M] (c : M ≃+* M) (w : HeightOneSpectrum (𝓞 M)) :
    Formalism.ConjugateSelfDual.normV (conjSrc c w) = Formalism.ConjugateSelfDual.normV w := by sorry
