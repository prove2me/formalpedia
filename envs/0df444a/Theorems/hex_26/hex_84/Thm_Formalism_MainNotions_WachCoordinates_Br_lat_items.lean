-- Prove2me | Theorems.hex_26.hex_84.Thm_Formalism_MainNotions_WachCoordinates_Br_lat_items
-- name    : Formalism.MainNotions.WachCoordinates.Br.lat_items
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:02:31.079158+00:00
-- url     : https://prove2.me/theorems/2684f290-51fe-5264-85ba-ca95f29ae1a3
-- title:
--   Br: lat items
-- statement:
--   The Br construction uses the lat items property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L494-L508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L494-L508

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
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
    {I : BaseId W} {T : LocLat G Qp LL O}

theorem Formalism.MainNotions.WachCoordinates.Br.lat_items [IsDomain O] (Q : LocalWachInputs W I) (hcrys : IsCrys PD T.ρ) {M h : ZMod n → ℕ}
    (hJ : ∀ i, JumpsAtE PD T W.emb i (Set.Icc (-(M i : ℤ)) (h i))) (C : Coord W I T) :
    (latOf C).P9 ∧ (∀ i m, M i ≤ m → (latOf C).P5M i m) ∧ (∀ i m, h i ≤ m → (latOf C).FrobeniusCobounded i m) ∧
      (∀ i, (latOf C).Free i) ∧ (∀ c k, (latOf C).PullFree c k) ∧ (latOf C).LTors ∧
      (latOf C).Inv PowerSeries.X ∧ ∀ s, (latOf C).Inv (I.Bs.p s) := by sorry
