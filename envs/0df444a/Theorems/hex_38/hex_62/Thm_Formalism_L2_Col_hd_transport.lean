-- Prove2me | Theorems.hex_38.hex_62.Thm_Formalism_L2_Col_hd_transport
-- name    : Formalism.L2.Col.hd_transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:45:29.936903+00:00
-- url     : https://prove2.me/theorems/386287f7-ab22-51cf-8bdf-38d99040b301
-- title:
--   Col: hd transport
-- statement:
--   The Col construction uses the hd transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHDisc.lean#L101-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHDisc.lean#L101-L121

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

theorem Formalism.L2.Col.hd_transport (e : M ≃ₗ[R] M') (A B : Submodule R M) (A' B' : Submodule R M') (hA : ∀ x, e x ∈ A' ↔ x ∈ A)
    (hB : ∀ x, e x ∈ B' ↔ x ∈ B) :
    Nonempty ((A ⧸ B.comap A.subtype) ≃ₗ[R] (A' ⧸ B'.comap A'.subtype)) := by sorry
