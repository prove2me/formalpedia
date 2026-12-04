-- Prove2me | Theorems.hex_2a.hex_38.Thm_GlobalTheory_BorelChar_prod_shift_eq_prod_ite
-- name    : GlobalTheory.BorelChar.prod_shift_eq_prod_ite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:57:31.970435+00:00
-- url     : https://prove2.me/theorems/2a386157-fa8d-5730-a0cf-d26b19d6f228
-- title:
--   Borel Char: prod shift eq prod ite
-- statement:
--   The Borel Char construction uses the prod shift eq prod ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ProdSplitConjugateEmbeddings.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ProdSplitConjugateEmbeddings.lean#L13-L24

import Mathlib
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Definitions.hex_56.hex_96.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameExBor
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_e9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormDiagEqNormBdiag
import Definitions.hex_3b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ProdSplitConjugateEmbeddings
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.BorelChar.prod_shift_eq_prod_ite (m p0 r : ℕ) (hm : p0 + m = r) (f : ℕ → ℂ) :
    ∏ i : Fin m, f (p0 + i) = ∏ j : Fin r, (if p0 ≤ (j : ℕ) then f j else 1) := by sorry
