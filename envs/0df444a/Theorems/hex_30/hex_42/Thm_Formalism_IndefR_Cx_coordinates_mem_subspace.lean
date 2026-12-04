-- Prove2me | Theorems.hex_30.hex_42.Thm_Formalism_IndefR_Cx_coordinates_mem_subspace
-- name    : Formalism.IndefR.Cx.coordinates_mem_subspace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T12:58:16.469327+00:00
-- url     : https://prove2.me/theorems/3042b62c-544c-5c58-8b6a-055854c147eb
-- title:
--   Cx: coordinates mem subspace
-- statement:
--   The Cx construction uses the coordinates mem subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftCoordinatesInGoodPartFamily.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftCoordinatesInGoodPartFamily.lean#L96-L98

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_58.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}

theorem Formalism.IndefR.Cx.coordinates_mem_subspace {B : BlockDat K G Pl0} (ℓ : Lvl K G) (Z : Submodule K B.S.Forms) (y : Fin (B.dZ ℓ Z) → K) :
    B.toF ℓ Z y ∈ Z := by sorry
