-- Prove2me | Theorems.hex_0c.hex_ab.Thm_Formalism_L2_Col_FrExact_over
-- name    : Formalism.L2.Col.FrExact.over
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:55:55.515433+00:00
-- url     : https://prove2.me/theorems/0cabb4e7-b0c5-51ec-a055-70da89d33ade
-- title:
--   Fr Exact: over
-- statement:
--   The Fr Exact construction uses the over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQExact.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQExact.lean#L21-L25

import Definitions.hex_7d.hex_e0.Def_Formalism_LocalToGlobal_Columns_TwQLat
import Definitions.hex_7e.hex_f0.Def_Formalism_LocalToGlobal_Columns_TwQExact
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

theorem Formalism.L2.Col.FrExact.over {q : QLoc hc n Q Θ} {x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} {p : DecoF E n ST SG Q} (h : FrExact q x p) :
    FrOver q x p := by sorry
