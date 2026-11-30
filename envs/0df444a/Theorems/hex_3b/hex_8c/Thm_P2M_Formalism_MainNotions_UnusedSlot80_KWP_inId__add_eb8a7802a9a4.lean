-- Prove2me | Theorems.hex_3b.hex_8c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId__add_eb8a7802a9a4
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId__add_eb8a7802a9a4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:29:05.263364+00:00
-- url     : https://prove2.me/theorems/3b8caf71-1873-595b-abf2-252163b533eb
-- title:
--   P2 M Formalism Main Notions Unused Slot80 KWP in Id  add eb8a7802a9a4: P2 M Formalism Main Notions Unused Slot80 KWP in Id  add eb8a7802a9a4
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 KWP in Id  add eb8a7802a9a4 construction uses the P2 M Formalism Main Notions Unused Slot80 KWP in Id  add eb8a7802a9a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsGammaPi0EqPi0Mul.lean#L325-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsGammaPi0EqPi0Mul.lean#L325-L330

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
open Formalism.MainNotions.UnusedSlot80.ToolsR Formalism.MainNotions.WachCoordinates

theorem P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId__add_eb8a7802a9a4 {a : ZMod n} {e : ℕ} {α : ℕ → ℤ} {f g : W.EE} (hf : InIdπ W a e α f)
    (hg : InIdπ W a e α g) : InIdπ W a e α (f + g) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«KWP».«inIdπ_add» := P2M_Formalism_MainNotions_UnusedSlot80_KWP_inId__add_eb8a7802a9a4
