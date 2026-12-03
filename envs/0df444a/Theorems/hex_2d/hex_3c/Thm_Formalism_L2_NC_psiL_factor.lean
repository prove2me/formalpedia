-- Prove2me | Theorems.hex_2d.hex_3c.Thm_Formalism_L2_NC_psiL_factor
-- name    : Formalism.L2.NC.psiL_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:28:55.065465+00:00
-- url     : https://prove2.me/theorems/2d3c48d4-f12a-4f08-8b7b-cca690eec45e
-- title:
--   NC: psi L factor
-- statement:
--   The NC construction uses the psi L factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L136-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L136-L168

import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
variable (D : D7)

theorem Formalism.L2.NC.psiL_factor (a : D.nd.Loc) :
    ∃ f : D.ntw.RCG (D.ntw.twOf a) (D.nd.Q a) →* (D.nd.O a)ˣ,
      f.comp (D.ntw.art (D.ntw.twOf a) (D.nd.Q a)) = D.ntw.psiL a := by sorry
