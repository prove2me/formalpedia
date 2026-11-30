-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration.filS_one_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:12:47.187441+00:00
-- url     : https://prove2.me/submissions/ef38ac62-7ac4-4422-b057-902c1f5e4fab

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_52.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCore
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_64.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenThreeThickLetters
import Theorems.hex_83.hex_c2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_filS_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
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
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
theorem _root_.solution (T : LocLat G Qp LL O) (a : ZMod n) (u : ℤ) (x : T.V ⊗[Qp] B)
    (hx : x ∈ FilS W T a 0 u) : φVB PD (LL := LL) (V := T.V) x ∈ FilS W T (a + 1) 1 u := by
  rw [filS_zero_iff] at hx
  unfold FilS
  rw [pow_one, Nat.cast_one, add_sub_cancel_right]
  exact Submodule.mem_map_of_mem hx
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
