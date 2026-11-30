-- Prove2me | Theorems.hex_04.hex_48.Thm_Formalism_MainNotions_WachCoordinates_Br_brHyp_of
-- name    : Formalism.MainNotions.WachCoordinates.Br.brHyp_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:09:33.070132+00:00
-- url     : https://prove2.me/theorems/04488966-d1c2-583f-a97a-0eb3f8b01d63
-- title:
--   Br: br Hyp of
-- statement:
--   The Br construction uses the br Hyp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CrystallineLiftingEveryOrdering.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CrystallineLiftingEveryOrdering.lean#L153-L157

import Definitions.hex_17.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThmELiftAtOf
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Definitions.hex_2b.hex_4e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusCocycleOfRhoData
import Definitions.hex_a2.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealExtOfExact
import Definitions.hex_07.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcParametersShiftInvariant
import Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
attribute [instance] BrData2.ksRing BrData2.ksAlg
variable [Fintype (K →ₐ[Qp] LL)]

theorem Formalism.MainNotions.WachCoordinates.Br.brHyp_of {Cc : ℝ} (H : BrHyp2 W Cc) (hnat : W.ClKNat) : BrHyp W := by sorry
