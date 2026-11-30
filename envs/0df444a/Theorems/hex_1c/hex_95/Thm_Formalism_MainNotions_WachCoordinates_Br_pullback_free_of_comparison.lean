-- Prove2me | Theorems.hex_1c.hex_95.Thm_Formalism_MainNotions_WachCoordinates_Br_pullback_free_of_comparison
-- name    : Formalism.MainNotions.WachCoordinates.Br.pullback_free_of_comparison
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:03:47.446309+00:00
-- url     : https://prove2.me/theorems/1c952606-1b74-49e1-a114-41850af9f847
-- title:
--   Br: pullback free of comparison
-- statement:
--   The Br construction uses the pullback free of comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L441-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L441-L451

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
variable {O' : Type} [CommRing O'] {B' : Formalism.ExponentWindows.E.Base O'} {n' : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O') V]

theorem Formalism.MainNotions.WachCoordinates.Br.pullback_free_of_comparison [IsDomain O'] (L : Formalism.ExponentWindows.E.Lat B' n' V) (hp : ∀ s, B'.p s ≠ 0) {r : ℕ}
    (hfree : ∀ i, ∃ e : Fin r → V, LinearIndependent (PowerSeries O') e ∧
      Submodule.span (PowerSeries O') (Set.range e) = L.N i)
    (m h : ZMod n' → ℕ) (hM : ∀ i, L.P5M i (m i)) (hh : ∀ i, L.FrobeniusCobounded i (h i)) (c : ZMod n') (k : ℕ) :
    L.PullFree c k := by sorry
