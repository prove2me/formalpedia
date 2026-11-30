-- Prove2me | Theorems.hex_2f.hex_d8.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP__E_const_368f9fedef01
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_KWP__E_const_368f9fedef01
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:29:02.847414+00:00
-- url     : https://prove2.me/theorems/2fd887f5-607f-544e-9d5e-7af8a79ef200
-- title:
--   P2 M Formalism Main Notions Unused Slot80 KWP  E const 368f9fedef01: P2 M Formalism Main Notions Unused Slot80 KWP  E const 368f9fedef01
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 KWP  E const 368f9fedef01 construction uses the P2 M Formalism Main Notions Unused Slot80 KWP  E const 368f9fedef01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsGammaPi0EqPi0Mul.lean#L366-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsGammaPi0EqPi0Mul.lean#L366-L371

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE

theorem P2M_Formalism_MainNotions_UnusedSlot80_KWP__E_const_368f9fedef01 (c : ZMod n) (x : O) :
    W.γE W.gam (ιE (letE c) * algebraMap O W.EE x) = ιE (letE c) * algebraMap O W.EE x := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«KWP».«γE_const» := P2M_Formalism_MainNotions_UnusedSlot80_KWP__E_const_368f9fedef01
