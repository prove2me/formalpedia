-- Prove2me | Theorems.hex_21.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_Br_glueInt_apply
-- name    : Formalism.L2.GlobalTheoryTheory.Br.glueInt_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:40:19.677426+00:00
-- url     : https://prove2.me/theorems/21fedf4a-e156-4c15-9f2b-0eafcb53b083
-- title:
--   Br: glue Int apply
-- statement:
--   The Br construction uses the glue Int apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/AdelicLocalLattice.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/AdelicLocalLattice.lean#L54-L56

import Definitions.hex_de.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InclEMemTensInt
import Definitions.hex_d5.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_AdelicLocalLattice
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
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.L2.GlobalTheoryTheory.Br.glueInt_apply (r : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F)
    (hr : ∀ v, r v ∈ v.adicCompletionIntegers F) (v : HeightOneSpectrum (𝓞 F)) :
    glueInt r hr v = r v := by sorry
