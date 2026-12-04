-- Prove2me | Theorems.hex_40.hex_76.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_arc_proposition_alternative
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.arc_proposition_alternative
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:17:21.075178+00:00
-- url     : https://prove2.me/theorems/4076c509-a063-57e1-9cea-8de2d1279e55
-- title:
--   Frobenius Power Series: arc proposition alternative
-- statement:
--   The Frobenius Power Series construction uses the arc proposition alternative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcPropositionAlternative.lean#L133-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcPropositionAlternative.lean#L133-L200

import Definitions.hex_40.hex_7b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcSingleTypeBound
import Definitions.hex_9d.hex_5c.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthOneOrTwoCaseC
import Definitions.hex_59.hex_1e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthOneOrTwoCaseB
import Definitions.hex_e7.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsLiftsAtArcOfOfUpEqFalse
import Definitions.hex_e8.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthTwoCaseDown
import Definitions.hex_41.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsExponentLeAndLiftsAtArc
import Definitions.hex_36.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThinLetterTypeBis
import Definitions.hex_85.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthThreeCaseC
import Definitions.hex_e2.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthThreeCaseD
import Definitions.hex_3c.hex_a8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcPropositionAlternative
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.arc_proposition_alternative [NeZero n] [Fintype (K →ₐ[Qp] LL)] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (W : LocWach PD LL O v n) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) {b w S η m : ℕ} {up : ZMod n → Bool}
    {size Mi hi : ZMod n → ℕ} (hB : HypB PD W T₁ T₂ F b w S η m up size Mi hi)
    (CR : ℝ) (hWR : Formalism.MainNotions.LiftingTheory.coreWR W CR)
    (hW₁ : Win W (arcOf b w S η up size) T₁) (hW₂ : Win W (arcOf b w S η up size) T₂) (hH : Formalism.MainNotions.LiftingTheory.coreH W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W)
    (hRelay : RelayCore W) (hArc : ArcCore W) (hArcL : ArcLCore W) (hNN : UnivNNCore W)
    (hSat : SATcore W) (hSatP : Formalism.MainNotions.ArcLiftingSetup.SATPcore W) (hKill : KillerLevCore W) (hR2 : R2)
    (hO : ∀ x : O, 0 ≤ v (algebraMap O LL x)) (hOv : ∀ x : LL, 0 ≤ v x → ∃ y : O, algebraMap O LL y = x)
    (hinj : Function.Injective (algebraMap O LL))
    (hP2 : Formalism.MainNotions.DeltaInvariantLattices.P2W W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hpi0 : ∃ u ∈ W.AΔ, W.γA W.gam W.π₀ = W.π₀ * u)
    (hSec : ArcSecMapCore W) (hGL : ArcGamLiftCore W) (hHF : HorFrameCore W) (hFL : ArcFilLowCore W)
    (rr : ℕ) (hrr : (rr : ℝ) ≤ 3 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size)
    (hkill : ∀ c ∈ (arcOf b w S η up size).cuts, Formalism.MainNotions.LiftingTheory.KillsΔ W F c (Formalism.MainNotions.LiftingTheory.lp W rr))
    (c : ZMod n) (hc : c ∈ (arcOf b w S η up size).cuts) {d : ℕ} (bb : Fin d → W.DD T₂)
    (sol : Fin d → ℕ → Fin d → LL)
    (hbb : IsHor W T₂ (c - (((arcOf b w S η up size).len c : ℕ) : ZMod n)) bb sol) (k₀ : Fin d)
    (hk₀ : InLpp W (arcOf b w S η up size) T₂ c bb k₀) (f : W.EE) (hf : InFF W (arcOf b w S η up size) c f) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (hP3 : Formalism.MainNotions.DeltaInvariantLattices.P3W W) (hP4 : Formalism.MainNotions.DeltaInvariantLattices.P4W W Pt)
    (hPtEx : ∀ (i : ZMod n) (τ : K →ₐ[Qp] LL), Formalism.MainNotions.LiftingTheory.Over W τ i →
      ∃ ζ : LL, ζ ^ PD.p = 1 ∧ ζ ≠ 1 ∧ Pt i ζ τ)
    (hC4 : Formalism.MainNotions.N.LetterConditionLocal W)
    (hP5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (Cb : ℝ) (hCb : 2 ≤ Cb) (halt : Alt b η up size)
    (hscope : (arcOf b w S η up size).len c ≤ 2 ∨ 40 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size ≤ (b : ℝ) / 4) :
    ∃ e₁ : ℕ, (e₁ : ℝ) ≤ 40 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size + η * bandI PD.p b w S η size Cb ∧
      LiftsAt W (arcOf b w S η up size) F c bb sol k₀ f e₁ := by sorry
