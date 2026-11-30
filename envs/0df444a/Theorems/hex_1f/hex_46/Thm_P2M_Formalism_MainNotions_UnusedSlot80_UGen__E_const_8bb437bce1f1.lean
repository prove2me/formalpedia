-- Prove2me | Theorems.hex_1f.hex_46.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UGen__E_const_8bb437bce1f1
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UGen__E_const_8bb437bce1f1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:31:17.299791+00:00
-- url     : https://prove2.me/theorems/1f461bb2-c30f-545f-ba12-d9ce197bee62
-- title:
--   P2 M Formalism Main Notions Unused Slot80 UGen  E const 8bb437bce1f1: P2 M Formalism Main Notions Unused Slot80 UGen  E const 8bb437bce1f1
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 UGen  E const 8bb437bce1f1 construction uses the P2 M Formalism Main Notions Unused Slot80 UGen  E const 8bb437bce1f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvLevAtOf.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvLevAtOf.lean#L52-L56

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_8d.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_GenOfKiller
import Definitions.hex_af.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevAtOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
local notation "aev" => Polynomial.aeval (AlgHom.toLinearMap (W.γE W.gam) : Module.End O W.EE)

theorem P2M_Formalism_MainNotions_UnusedSlot80_UGen__E_const_8bb437bce1f1 (a : ZMod n) (x : O) :
    W.γE W.gam (ιE (letE a) * algebraMap O W.EE x) = ιE (letE a) * algebraMap O W.EE x := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UGen».«γE_const» := P2M_Formalism_MainNotions_UnusedSlot80_UGen__E_const_8bb437bce1f1
