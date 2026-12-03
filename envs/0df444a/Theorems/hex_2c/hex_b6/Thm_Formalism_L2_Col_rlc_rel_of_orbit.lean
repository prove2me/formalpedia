-- Prove2me | Theorems.hex_2c.hex_b6.Thm_Formalism_L2_Col_rlc_rel_of_orbit
-- name    : Formalism.L2.Col.rlc_rel_of_orbit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:13:19.297155+00:00
-- url     : https://prove2.me/theorems/2cb69899-d9da-5160-b17f-52a7d305ff04
-- title:
--   Col: rlc rel of orbit
-- statement:
--   The Col construction uses the rlc rel of orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L59-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L59-L90

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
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
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))

theorem Formalism.L2.Col.rlc_rel_of_orbit {x y : UAd hc n} (a : UF E n × H)
    (h : decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
      a • decoOf ST SG (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) :
    ∃ (γ : URat hc n) (k : levU hc n ST SG H), ratHom hc n γ = a.1 ∧ levRed hc n ST SG H k = a.2 ∧
      (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = Formalism.UG.bc (iA F E) (γ : GL (Fin n) E) *
        (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) * (k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ := by sorry
