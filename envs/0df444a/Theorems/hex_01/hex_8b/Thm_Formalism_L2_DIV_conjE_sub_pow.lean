-- Prove2me | Theorems.hex_01.hex_8b.Thm_Formalism_L2_DIV_conjE_sub_pow
-- name    : Formalism.L2.DIV.conjE_sub_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:23:57.808145+00:00
-- url     : https://prove2.me/theorems/018b8d98-cf50-5f04-909e-75c0967b4117
-- title:
--   DIV: conj E sub pow
-- statement:
--   The DIV construction uses the conj E sub pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundColumns.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundColumns.lean#L32-L43

import Mathlib
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_9a.hex_5b.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundColumns
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] {M M₂ : Type} [AddCommGroup M] [Module K M] [AddCommGroup M₂] [Module K M₂]
  (e : M ≃ₗ[K] M₂)

theorem Formalism.L2.DIV.conjE_sub_pow (f : Module.End K M) (μ : K) (k : ℕ) :
    (e.conj f - μ • (1 : Module.End K M₂)) ^ k = e.conj ((f - μ • (1 : Module.End K M)) ^ k) := by sorry
