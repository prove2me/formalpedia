-- Prove2me | Theorems.hex_25.hex_92.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta____X_7066e1baacf0
-- name    : P2M_Formalism_MainNotions_LiftingTheory_lifta____X_7066e1baacf0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:14:20.742209+00:00
-- url     : https://prove2.me/theorems/25925a33-c4b4-5e1f-9a3a-5344e3dd2ed4
-- title:
--   P2 M Formalism Main Notions Lifting Theory lifta    X 7066e1baacf0: P2 M Formalism Main Notions Lifting Theory lifta    X 7066e1baacf0
-- statement:
--   The P2 M Formalism Main Notions Lifting Theory lifta    X 7066e1baacf0 construction uses the P2 M Formalism Main Notions Lifting Theory lifta    X 7066e1baacf0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L1399-L1407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L1399-L1407

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA
attribute [local instance] lifta_towZ

theorem P2M_Formalism_MainNotions_LiftingTheory_lifta____X_7066e1baacf0 (W : LocWach PD LL O v n) (R : lifta_Ring W) (hs : W.s = 1)
    (T : LocLat G Qp LL O) (m : W.DD T) (hm : m ∈ W.N T) : ∃ m' ∈ W.N T, W.X • m' = W.π₀ • m := by sorry

alias «Formalism».«MainNotions».«LiftingTheory».«lifta_π₀_X» := P2M_Formalism_MainNotions_LiftingTheory_lifta____X_7066e1baacf0
