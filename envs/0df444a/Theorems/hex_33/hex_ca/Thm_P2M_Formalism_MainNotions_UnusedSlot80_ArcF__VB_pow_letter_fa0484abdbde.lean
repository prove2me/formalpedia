-- Prove2me | Theorems.hex_33.hex_ca.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_pow_letter_fa0484abdbde
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_pow_letter_fa0484abdbde
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:36:58.496824+00:00
-- url     : https://prove2.me/theorems/33cadbe8-e57b-4017-a3d0-25c569014b5d
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Arc F  VB pow letter fa0484abdbde: P2 M Formalism Main Notions Unused Slot80 Arc F  VB pow letter fa0484abdbde
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Arc F  VB pow letter fa0484abdbde construction uses the P2 M Formalism Main Notions Unused Slot80 Arc F  VB pow letter fa0484abdbde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfMembership.lean#L127-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ArcCoordinatesOfMembership.lean#L127-L135

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_pow_letter_fa0484abdbde (T : LocLat G Qp LL O) (i : ZMod n) {x : T.V ⊗[Qp] B}
    (hx : x ∈ DcrisL PD T.ρ (W.emb i)) (e : ℕ) :
    ((φVB PD (LL := LL) (V := T.V)) ^ e) x ∈ DcrisL PD T.ρ (W.emb (i + (e : ZMod n))) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«ArcF».«φVB_pow_letter» := P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_pow_letter_fa0484abdbde
