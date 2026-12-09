-- Prove2me | Theorems.hex_11.hex_89.Thm_Formalism_L2_Col_updn_decoRaw_eq
-- name    : Formalism.L2.Col.updn_decoRaw_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:58:44.419703+00:00
-- url     : https://prove2.me/theorems/1189def9-2122-576c-851d-ffd99d2600fa
-- title:
--   Col: updn deco Raw eq
-- statement:
--   The Col construction uses the updn deco Raw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnLoc.lean#L156-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnLoc.lean#L156-L180

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable [StarRing E]
variable [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.updn_decoRaw_eq (v : HeightOneSpectrum (𝓞 F)) (x y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (h : Deco.SameOff ST SG v (decoRaw ST SG y) (decoRaw ST SG x)) :
    decoRaw ST SG (y * rll_put n v (bc (prV (E := E) v) (y⁻¹ * x))) = decoRaw ST SG x := by sorry
