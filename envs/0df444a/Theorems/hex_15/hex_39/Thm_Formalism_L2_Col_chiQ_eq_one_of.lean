-- Prove2me | Theorems.hex_15.hex_39.Thm_Formalism_L2_Col_chiQ_eq_one_of
-- name    : Formalism.L2.Col.chiQ_eq_one_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:59:06.820822+00:00
-- url     : https://prove2.me/theorems/15397078-40ae-523e-9953-b115b6d904d6
-- title:
--   Col: chi Q eq one of
-- statement:
--   The Col construction uses the chi Q eq one of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLev.lean#L234-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLev.lean#L234-L244

import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
import Definitions.hex_39.hex_e8.Def_Formalism_LocalToGlobal_Columns_TwQLev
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
open Formalism.L2.DIV (Pl kP St redAt redFn underPl)
open Formalism.UG
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {Θ : LevQFam E K n Q}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
variable (q : QLoc hc n Q Θ) (H : Subgroup (GLG E n SG))
variable {π : 𝓞 E} {T f : ℕ} (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)))
variable (q : QLoc hc n Q Θ)
variable (hc n)

theorem Formalism.L2.Col.chiQ_eq_one_of (σ₀ : K →+* ℂ) (x : levUQ hc n ST SG Q (Subgroup.pi Set.univ Hw) q)
    (h1 : ∀ P : Q, bc (prV (E := E) (qv F P.1)) x.1 = 1) : chiQ q _ σ₀ x = 1 := by sorry
