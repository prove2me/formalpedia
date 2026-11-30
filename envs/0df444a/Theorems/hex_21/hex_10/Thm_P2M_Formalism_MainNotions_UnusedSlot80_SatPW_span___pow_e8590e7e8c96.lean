-- Prove2me | Theorems.hex_21.hex_10.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_span___pow_e8590e7e8c96
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_SatPW_span___pow_e8590e7e8c96
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:06:42.053136+00:00
-- url     : https://prove2.me/theorems/21105634-7c69-5d8f-851f-5952bf83912c
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Sat PW span   pow e8590e7e8c96: P2 M Formalism Main Notions Unused Slot80 Sat PW span   pow e8590e7e8c96
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Sat PW span   pow e8590e7e8c96 construction uses the P2 M Formalism Main Notions Unused Slot80 Sat PW span   pow e8590e7e8c96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationPullbackOfRingCondition.lean#L36-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationPullbackOfRingCondition.lean#L36-L58

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatPW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers Formalism.MainNotions.UnusedSlot80.SatW
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_SatPW_span___pow_e8590e7e8c96 (T : LocLat G Qp LL O) {r : ℕ} (b : Fin r → W.DD T)
    (hspan : Submodule.span W.EE (Set.range b) = ⊤)
    (hφ : ∀ j, b j ∈ Submodule.span W.EE (Set.range fun i => W.φD T (b i))) (e : ℕ) :
    Submodule.span W.EE (Set.range fun i => ((W.φD T) ^ e) (b i)) = ⊤ := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«SatPW».«span_φ_pow» := P2M_Formalism_MainNotions_UnusedSlot80_SatPW_span___pow_e8590e7e8c96
