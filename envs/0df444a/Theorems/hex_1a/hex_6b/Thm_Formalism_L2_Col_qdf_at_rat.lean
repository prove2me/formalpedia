-- Prove2me | Theorems.hex_1a.hex_6b.Thm_Formalism_L2_Col_qdf_at_rat
-- name    : Formalism.L2.Col.qdf_at_rat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T20:44:34.4623+00:00
-- url     : https://prove2.me/theorems/1a6bc679-d79f-5501-96ee-cb568c8be822
-- title:
--   Col: qdf at rat
-- statement:
--   The Col construction uses the qdf at rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQOrb.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQOrb.lean#L19-L22

import Definitions.hex_0c.hex_77.Def_Formalism_LocalToGlobal_Columns_QdfFrameRatio
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_75.hex_3d.Def_Formalism_LocalToGlobal_Columns_TwQOrb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG Formalism.HermitianLatticesTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}

theorem Formalism.L2.Col.qdf_at_rat (q : QLoc hc n Q Θ) (P : Q) (γ : GL (Fin n) E) : q.at P (bc (iA F E) γ) = bc (q.phi P) γ := by sorry
