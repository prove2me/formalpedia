-- Prove2me | Theorems.hex_30.hex_3f.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_let__mul_single_96039c62ae07
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_let__mul_single_96039c62ae07
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:04:30.559596+00:00
-- url     : https://prove2.me/theorems/303f3df0-daa8-591f-b5b7-86c041fda786
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound MC let  mul single 96039c62ae07: P2 M Formalism Main Notions N Pv Local Length Bound MC let  mul single 96039c62ae07
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound MC let  mul single 96039c62ae07 construction uses the P2 M Formalism Main Notions N Pv Local Length Bound MC let  mul single 96039c62ae07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ConstantCoeffQZeroEqP.lean#L151-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ConstantCoeffQZeroEqP.lean#L151-L156

import Mathlib
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Definitions.hex_c3.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsInfFilVEqBot
import Definitions.hex_51.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepOfSpan
import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ConstantCoeffQZeroEqP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.MC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_let__mul_single_96039c62ae07 (c : ZMod n) (a : PowerSeries O) :
    (letπ : LetA O n) * Pi.single c a = Pi.single c (PowerSeries.X * a) := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«MC».«letπ_mul_single» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_let__mul_single_96039c62ae07
