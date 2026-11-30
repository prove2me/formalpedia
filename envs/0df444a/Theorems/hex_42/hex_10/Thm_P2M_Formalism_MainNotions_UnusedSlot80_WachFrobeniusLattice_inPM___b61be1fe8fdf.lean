-- Prove2me | Theorems.hex_42.hex_10.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM___b61be1fe8fdf
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM___b61be1fe8fdf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:02:45.661502+00:00
-- url     : https://prove2.me/theorems/42105c8c-ccce-43f5-874b-94e9818cc8d8
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Wach Frobenius Lattice in PM   b61be1fe8fdf: P2 M Formalism Main Notions Unused Slot80 Wach Frobenius Lattice in PM   b61be1fe8fdf
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Wach Frobenius Lattice in PM   b61be1fe8fdf construction uses the P2 M Formalism Main Notions Unused Slot80 Wach Frobenius Lattice in PM   b61be1fe8fdf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/WachFrobeniusLatticeUnramifiedFunctor.lean#L348-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/WachFrobeniusLatticeUnramifiedFunctor.lean#L348-L353

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
open Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}

theorem P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM___b61be1fe8fdf {T : LocLat G Qp LL O} {M : ℕ} (hR : RingA W) {z : W.DD T} (hz : InPM T M z) :
    ∀ δ ∈ W.DelF, W.γD T δ z = z := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«WachFrobeniusLattice».«inPM_Δ» := P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM___b61be1fe8fdf
