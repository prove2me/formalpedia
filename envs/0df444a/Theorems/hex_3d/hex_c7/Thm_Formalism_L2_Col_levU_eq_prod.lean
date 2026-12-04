-- Prove2me | Theorems.hex_3d.hex_c7.Thm_Formalism_L2_Col_levU_eq_prod
-- name    : Formalism.L2.Col.levU_eq_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:06:21.229953+00:00
-- url     : https://prove2.me/theorems/3dc7f518-c5f5-5a52-9bb6-bee88b2e8262
-- title:
--   Col: lev U eq prod
-- statement:
--   The Col construction uses the lev U eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLoc.lean#L181-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLoc.lean#L181-L206

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.levU_eq_prod (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)))
    (x : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
    x ∈ levU hc n ST SG (Subgroup.pi Set.univ Hw) ↔
      x ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (FiniteAdeleRing (𝓞 F) F) ∧
        ∀ v, bc (prV (E := E) v) x ∈ levLoc hc n ST SG (Subgroup.pi Set.univ Hw) v := by sorry
