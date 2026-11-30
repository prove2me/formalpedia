-- Prove2me | Theorems.hex_19.hex_a5.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_sum_947ea933fea1
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_sum_947ea933fea1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:09:32.666204+00:00
-- url     : https://prove2.me/theorems/19a54fe6-4603-5432-bde1-2a27ae048a60
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Relay2 In N i sum 947ea933fea1: P2 M Formalism Main Notions Unused Slot80 Relay2 In N i sum 947ea933fea1
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Relay2 In N i sum 947ea933fea1 construction uses the P2 M Formalism Main Notions Unused Slot80 Relay2 In N i sum 947ea933fea1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L62-L69

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_sum_947ea933fea1 (T : LocLat G Qp LL O) (c : ZMod n) {ι : Type} (s : Finset ι) (f : ι → W.DD T)
    (hf : ∀ i ∈ s, Formalism.MainNotions.LiftingTheory.InNΔi W T c (f i)) : Formalism.MainNotions.LiftingTheory.InNΔi W T c (∑ i ∈ s, f i) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Relay2».«InNΔi_sum» := P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_sum_947ea933fea1
