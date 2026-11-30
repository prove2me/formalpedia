-- Prove2me | Theorems.hex_33.hex_55.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmp_qpphi
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.cmp_qpphi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:48:56.910667+00:00
-- url     : https://prove2.me/theorems/335560c4-dc4b-4e1e-bb3b-e81f0ede8f45
-- title:
--   Local Length Bound: cmp qpphi
-- statement:
--   The Local Length Bound construction uses the cmp qpphi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/CmpOfMemX.lean#L90-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/CmpOfMemX.lean#L90-L108

import Definitions.hex_70.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusUniformizerPowDvd
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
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
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.cmp_qpphi [IsDomain O] (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T) {c : ZMod n} {B : ℕ}
    (hM : ∀ z ∈ W.Nl T (c - 1), W.Q ^ B • W.φD T z ∈ W.N T) {x : W.DD T} (hx : x ∈ W.N T)
    (hxi : (letE (c - 1) : LetA O n) • x = x) :
    Formalism.MainNotions.LiftingTheory.qp W ^ B • W.φD T x ∈ W.N T ∧
      Formalism.MainNotions.ArcLiftingSetup.cmpD W T (Formalism.MainNotions.LiftingTheory.qp W ^ B • W.φD T x) =
        (PD.p : LL) ^ B • φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T x) := by sorry
