-- Prove2me | Theorems.hex_42.hex_d0.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_letE_mul_self__5e61ae6cab16
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_letE_mul_self__5e61ae6cab16
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:50:55.982798+00:00
-- url     : https://prove2.me/theorems/42d00268-e043-5bc9-ae3a-f6e0ee1269fc
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound RL let E mul self  5e61ae6cab16: P2 M Formalism Main Notions N Pv Local Length Bound RL let E mul self  5e61ae6cab16
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound RL let E mul self  5e61ae6cab16 construction uses the P2 M Formalism Main Notions N Pv Local Length Bound RL let E mul self  5e61ae6cab16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/Pi0PowSmulInjective.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/Pi0PowSmulInjective.lean#L77-L81

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_3e.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_Pi0PowSmulInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.RL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_letE_mul_self__5e61ae6cab16 (c : ZMod n) : (letE c : LetA O n) * letE c = letE c := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«RL».«letE_mul_self'» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_letE_mul_self__5e61ae6cab16
