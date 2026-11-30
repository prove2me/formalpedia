-- Prove2me | Theorems.hex_20.hex_b7.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__V_inj_6bf9b1f06651
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__V_inj_6bf9b1f06651
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:59:06.056193+00:00
-- url     : https://prove2.me/theorems/20b7751f-f697-44a7-8073-ffc9a1887d4f
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound rk  V inj 6bf9b1f06651: P2 M Formalism Main Notions N Pv Local Length Bound rk  V inj 6bf9b1f06651
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound rk  V inj 6bf9b1f06651 construction uses the P2 M Formalism Main Notions N Pv Local Length Bound rk  V inj 6bf9b1f06651 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkMulVBFilCris.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkMulVBFilCris.lean#L91-L101

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_fe.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVOfNotJump
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__V_inj_6bf9b1f06651 : Function.Injective (ιV PD (LL := LL) (V := V)) := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«rk_ιV_inj» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__V_inj_6bf9b1f06651
