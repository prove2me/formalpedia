-- Prove2me | Theorems.hex_0a.hex_6c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_acoord_tele
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.acoord_tele
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:35:14.124011+00:00
-- url     : https://prove2.me/theorems/0a6ca759-7366-4af1-85e1-64315074c677
-- title:
--   Frobenius Power Series: acoord tele
-- statement:
--   The Frobenius Power Series construction uses the acoord tele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/AcoordSumVecMul.lean#L20-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/AcoordSumVecMul.lean#L20-L57

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_e5.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AcoordSumVecMul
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.acoord_tele {R : Type*} [CommRing R] {d : ℕ} (J : Ideal R) (c t : R) (N : ℕ) (hN : t ^ N ∈ J)
    (Z : Matrix (Fin d) (Fin d) R) (v : Fin d → R)
    (h : ∀ m, Matrix.vecMul v (c • (1 : Matrix (Fin d) (Fin d) R) + t • Z) m ∈ J) :
    ∀ m, c ^ N * v m ∈ J := by sorry
