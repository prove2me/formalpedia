-- Prove2me | Theorems.hex_1d.hex_ce.Thm_GlobalTheory_Published_StrongApprox_sigR_algebraMap
-- name    : GlobalTheory.Published.StrongApprox.sigR_algebraMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:32:31.845467+00:00
-- url     : https://prove2.me/theorems/1dce849d-9017-5963-872d-f08323737006
-- title:
--   Strong Approx: sig R algebra Map
-- statement:
--   The Strong Approx construction uses the sig R algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean#L156-L158

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.Published.StrongApprox.sigR_algebraMap (σ : E →ₐ[F] E) (t : AF F) :
    sigR (AF F) σ (algebraMap (AF F) (AF F ⊗[F] E) t) = algebraMap (AF F) (AF F ⊗[F] E) t := by sorry
