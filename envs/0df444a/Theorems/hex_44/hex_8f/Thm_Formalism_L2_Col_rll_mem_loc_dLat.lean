-- Prove2me | Theorems.hex_44.hex_8f.Thm_Formalism_L2_Col_rll_mem_loc_dLat
-- name    : Formalism.L2.Col.rll_mem_loc_dLat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:23:10.056105+00:00
-- url     : https://prove2.me/theorems/448f57a6-d310-5ec9-b5a4-612537617bf4
-- title:
--   Col: rll mem loc d Lat
-- statement:
--   The Col construction uses the rll mem loc d Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L158-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L158-L237

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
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
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E] (n : ℕ) [NeZero n]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem Formalism.L2.Col.rll_mem_loc_dLat (v : HeightOneSpectrum (𝓞 F)) (c : E) (hc0 : c ≠ 0) (z : Fin n → E ⊗[F] v.adicCompletion F) :
    z ∈ Formalism.L2.Herm.locL v (rll_dLat n c) ↔ (∀ i, i ≠ lastIdx n → z i ∈ Formalism.BasicNotions.intV E v) ∧
      inclE (F := F) (v.adicCompletion F) c * z (lastIdx n) ∈ Formalism.BasicNotions.intV E v := by sorry
