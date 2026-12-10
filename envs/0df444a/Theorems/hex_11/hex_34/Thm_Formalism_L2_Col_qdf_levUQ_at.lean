-- Prove2me | Theorems.hex_11.hex_34.Thm_Formalism_L2_Col_qdf_levUQ_at
-- name    : Formalism.L2.Col.qdf_levUQ_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:42:22.301328+00:00
-- url     : https://prove2.me/theorems/1134d9e9-0a0a-565f-b1b5-9a635edc8944
-- title:
--   Col: qdf lev UQ at
-- statement:
--   The Col construction uses the qdf lev UQ at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQOrb.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQOrb.lean#L34-L36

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

theorem Formalism.L2.Col.qdf_levUQ_at (H : Subgroup (GLG E n SG)) (q : QLoc hc n Q Θ) {κ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)}
    (h : κ ∈ levUQ hc n ST SG Q H q) (P : Q) : q.at P κ ∈ q.U P := by sorry
