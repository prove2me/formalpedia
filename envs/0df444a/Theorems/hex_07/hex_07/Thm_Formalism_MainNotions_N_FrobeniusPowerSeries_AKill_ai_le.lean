-- Prove2me | Theorems.hex_07.hex_07.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_AKill_ai_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.AKill.ai_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:55:31.602061+00:00
-- url     : https://prove2.me/theorems/070709d3-e1a6-4462-b081-242455a235ff
-- title:
--   AKill: ai le
-- statement:
--   The AKill construction uses the ai le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/HmaxLeAlt.lean#L26-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/HmaxLeAlt.lean#L26-L123

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_91.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_HmaxLeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.AKill
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.AKill.ai_le [NeZero n] [Fintype (K →ₐ[Qp] LL)] (W : LocWach PD LL O v n)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) {b w S η m : ℕ} {up : ZMod n → Bool}
    {size Mi hi : ZMod n → ℕ} (hB : HypB PD W T₁ T₂ F b w S η m up size Mi hi)
    (CR : ℝ) (hWR : Formalism.MainNotions.LiftingTheory.coreWR W CR) (a : ZMod n) :
    (Formalism.MainNotions.LiftingTheory.AI W F a : ℝ) ≤ ((size (a + 1) : ℝ) + S + η) / PD.p + 5 / 2 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size ∧
      (¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size (a + 2) →
        (Formalism.MainNotions.LiftingTheory.AI W F a : ℝ) ≤ ((size (a + 1) : ℝ) + S + η) / PD.p + 2 * Formalism.MainNotions.N.Ln17.Sg PD.p b w S η size) := by sorry
