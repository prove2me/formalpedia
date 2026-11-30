-- Prove2me | Theorems.hex_26.hex_a2.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LG__A_comm_pow_9b97691fb579
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LG__A_comm_pow_9b97691fb579
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:20:08.115139+00:00
-- url     : https://prove2.me/theorems/26a2a81a-0fd7-5c25-867b-668bb6ad6ef4
-- title:
--   P2 M Formalism Main Notions Unused Slot80 LG  A comm pow 9b97691fb579: P2 M Formalism Main Notions Unused Slot80 LG  A comm pow 9b97691fb579
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 LG  A comm pow 9b97691fb579 construction uses the P2 M Formalism Main Notions Unused Slot80 LG  A comm pow 9b97691fb579 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L464-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L464-L468

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
variable [IsDomain O] [CharZero O]
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.ToolsR PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
variable [IsDomain O] [CharZero O]

theorem P2M_Formalism_MainNotions_UnusedSlot80_LG__A_comm_pow_9b97691fb579 (δ g : W.Gam) (k : ℕ) (a : LetA O n) :
    W.γA δ ((W.γA g ^ k) a) = (W.γA g ^ k) (W.γA δ a) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LG».«γA_comm_pow» := P2M_Formalism_MainNotions_UnusedSlot80_LG__A_comm_pow_9b97691fb579
