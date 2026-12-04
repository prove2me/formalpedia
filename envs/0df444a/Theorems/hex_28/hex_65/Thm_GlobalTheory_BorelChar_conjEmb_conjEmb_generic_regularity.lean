-- Prove2me | Theorems.hex_28.hex_65.Thm_GlobalTheory_BorelChar_conjEmb_conjEmb_generic_regularity
-- name    : GlobalTheory.BorelChar.conjEmb_conjEmb_generic_regularity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:08:35.821506+00:00
-- url     : https://prove2.me/theorems/2865dccd-f4cd-5f65-a86a-ce982e0868cf
-- title:
--   Borel Char: conj Emb conj Emb generic regularity
-- statement:
--   The Borel Char construction uses the conj Emb conj Emb generic regularity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ProdSplitConjugateEmbeddings.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ProdSplitConjugateEmbeddings.lean#L44-L46

import Mathlib
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Definitions.hex_56.hex_96.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameExBor
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_e9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormDiagEqNormBdiag
import Definitions.hex_3b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ProdSplitConjugateEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
noncomputable section
open GlobalTheory GlobalTheory.BorelChar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {l : Level H} {r : ℕ}

theorem GlobalTheory.BorelChar.conjEmb_conjEmb_generic_regularity (τ : E →+* ℂ) : conjEmb (conjEmb τ) = τ := by sorry
