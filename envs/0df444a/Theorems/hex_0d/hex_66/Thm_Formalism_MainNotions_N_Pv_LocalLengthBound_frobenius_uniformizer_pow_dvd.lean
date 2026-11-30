-- Prove2me | Theorems.hex_0d.hex_66.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_frobenius_uniformizer_pow_dvd
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.frobenius_uniformizer_pow_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:37:38.706138+00:00
-- url     : https://prove2.me/theorems/0d66ee17-8d85-579a-88e7-6e062861f697
-- title:
--   Local Length Bound: frobenius uniformizer pow dvd
-- statement:
--   The Local Length Bound construction uses the frobenius uniformizer pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/FrobeniusUniformizerPowDvd.lean#L57-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/FrobeniusUniformizerPowDvd.lean#L57-L80

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_70.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusUniformizerPowDvd
import Theorems.hex_7f.hex_82.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_frobenius_uniformizer_pow_dvd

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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {W : LocWach PD LL O v n}

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.frobenius_uniformizer_pow_dvd [IsDomain O] (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) {c : ZMod n} {a : LetA O n}
    (ha : a ∈ W.AΔ) (hc : (letE c : LetA O n) * a = a) (h0 : PowerSeries.constantCoeff (a c) = 0) :
    ∃ g ∈ W.AΔ, a = W.π₀ * g := by sorry
