-- Prove2me | Theorems.hex_10.hex_96.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split2__D_lA_66432d025020
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Split2__D_lA_66432d025020
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:30:35.201214+00:00
-- url     : https://prove2.me/theorems/1096f5dc-bd9c-5419-a897-d3473ac65210
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Split2  D l A 66432d025020: P2 M Formalism Main Notions Unused Slot80 Split2  D l A 66432d025020
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Split2  D l A 66432d025020 construction uses the P2 M Formalism Main Notions Unused Slot80 Split2  D l A 66432d025020 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CancelUnitMulUniformizerPow.lean#L268-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CancelUnitMulUniformizerPow.lean#L268-L270

import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_Split2__D_lA_66432d025020 (T : LocLat G Qp LL O) (g : W.Gam) (k : ℕ) (x : W.DD T) :
    W.γD T g (lA W ^ k • x) = lA W ^ k • W.γD T g x := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Split2».«γD_lA» := P2M_Formalism_MainNotions_UnusedSlot80_Split2__D_lA_66432d025020
