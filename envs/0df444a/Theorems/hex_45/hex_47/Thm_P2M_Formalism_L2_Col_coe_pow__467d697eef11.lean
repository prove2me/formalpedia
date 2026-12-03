-- Prove2me | Theorems.hex_45.hex_47.Thm_P2M_Formalism_L2_Col_coe_pow__467d697eef11
-- name    : P2M_Formalism_L2_Col_coe_pow__467d697eef11
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:46:04.513579+00:00
-- url     : https://prove2.me/theorems/4547bd62-aa70-5648-96b9-8ca2c17426ea
-- title:
--   P2 M Formalism L2 Col coe pow  467d697eef11: P2 M Formalism L2 Col coe pow  467d697eef11
-- statement:
--   The P2 M Formalism L2 Col coe pow  467d697eef11 construction uses the P2 M Formalism L2 Col coe pow  467d697eef11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L89-L91

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
variable {O E V : Type} [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]

theorem P2M_Formalism_L2_Col_coe_pow__467d697eef11 (γ : V ≃ₗ[E] V) (k : ℕ) :
    (((γ ^ k : V ≃ₗ[E] V) : V →ₗ[E] V) : Module.End E V) = ((γ : V →ₗ[E] V) : Module.End E V) ^ k := by sorry

alias «Formalism».«L2».«Col».«coe_pow'» := P2M_Formalism_L2_Col_coe_pow__467d697eef11
