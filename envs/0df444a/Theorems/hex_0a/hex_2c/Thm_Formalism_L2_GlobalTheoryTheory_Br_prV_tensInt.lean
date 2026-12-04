-- Prove2me | Theorems.hex_0a.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_Br_prV_tensInt
-- name    : Formalism.L2.GlobalTheoryTheory.Br.prV_tensInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:35:28.875474+00:00
-- url     : https://prove2.me/theorems/0a2c5ad0-4293-5e3b-bc72-3f9e246a043e
-- title:
--   Br: pr V tens Int
-- statement:
--   The Br construction uses the pr V tens Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/PrVTensInt.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/PrVTensInt.lean#L16-L35

import Definitions.hex_a8.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DualLStable
import Definitions.hex_ab.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LatSOfMem
import Definitions.hex_4d.hex_a0.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_PrVTensInt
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.Br.prV_tensInt (v : HeightOneSpectrum (𝓞 F)) (s : E ⊗[F] FiniteAdeleRing (𝓞 F) F)
    (hs : s ∈ tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) :
    prV (E := E) v s ∈ tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring := by sorry
