-- Prove2me | Theorems.hex_3d.hex_3e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LevW_X_dvd_levC_q
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.LevW.X_dvd_levC_q
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:36:15.740954+00:00
-- url     : https://prove2.me/theorems/3d3e6341-af06-5a83-8688-5b3d1f703f2e
-- title:
--   Lev W: X dvd lev C q
-- statement:
--   The Lev W construction uses the X dvd lev C q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/XDvdLevCQ.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/XDvdLevCQ.lean#L49-L60

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_ee.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_XDvdLevCQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LevW
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.LevW.X_dvd_levC_q (i : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p) (hp : 2 ≤ PD.p) :
    PowerSeries.X ∣ levC W i ζ W.q₀ := by sorry
