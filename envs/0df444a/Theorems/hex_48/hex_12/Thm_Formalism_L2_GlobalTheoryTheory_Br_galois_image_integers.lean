-- Prove2me | Theorems.hex_48.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_Br_galois_image_integers
-- name    : Formalism.L2.GlobalTheoryTheory.Br.galois_image_integers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:26:59.961219+00:00
-- url     : https://prove2.me/theorems/48124704-d05d-4a1e-b8cc-ebbcde9850e4
-- title:
--   Br: galois image integers
-- statement:
--   The Br construction uses the galois image integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FixOrthogonalVector.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FixOrthogonalVector.lean#L15-L16

import Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound
import Definitions.hex_9b.hex_10.Def_Formalism_LocalToGlobal_HermitianForms_PrkSmul
import Definitions.hex_2a.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FixOrthogonalVector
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG Matrix
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.Br.galois_image_integers (σ : E →+* E) (r : 𝓞 E) : σ (r : E) ∈ (algebraMap (𝓞 E) E).range := by sorry
