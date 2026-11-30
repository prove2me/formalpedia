-- Prove2me | Theorems.hex_29.hex_12.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SplitP_act__VB_86d1290eb515
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_SplitP_act__VB_86d1290eb515
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:30:41.703251+00:00
-- url     : https://prove2.me/theorems/29121856-9048-5f85-9448-1494ffadffd2
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Split P act  VB 86d1290eb515: P2 M Formalism Main Notions Unused Slot80 Split P act  VB 86d1290eb515
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Split P act  VB 86d1290eb515 construction uses the P2 M Formalism Main Notions Unused Slot80 Split P act  VB 86d1290eb515 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FilCrisTriv.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FilCrisTriv.lean#L42-L47

import Definitions.hex_b7.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_StrictSesLetter
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_a7.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_FilCrisTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SplitP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.TruncatedSeriesCountingBounds
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
variable {V V' : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    {ρ : Representation LL G V} (f : V →ₗ[LL] V')

theorem P2M_Formalism_MainNotions_UnusedSlot80_SplitP_act__VB_86d1290eb515 (g : G) (z : V ⊗[Qp] B) :
    actVB PD ρ g (φVB PD (LL := LL) (V := V) z) = φVB PD (LL := LL) (V := V) (actVB PD ρ g z) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«SplitP».«act_φVB» := P2M_Formalism_MainNotions_UnusedSlot80_SplitP_act__VB_86d1290eb515
