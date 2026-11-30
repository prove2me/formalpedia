-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.GS.dvd_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:47.562161+00:00
-- url     : https://prove2.me/submissions/29510788-7553-4c14-a0b9-8e63bd622f3c

import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Theorems.hex_a8.hex_e8.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_res_C___34e7b40e9189
import Theorems.hex_9e.hex_5e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_dvd_of_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable {W : LocWach PD LL O v n} [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.GS
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {g h : PowerSeries O}
    (hg : g.map (IsLocalRing.residue O) ≠ 0) (hd : C ϖ ∣ g * h) : C ϖ ∣ h := by
  obtain ⟨k, hk⟩ := hd
  have h1 : (g * h).map (IsLocalRing.residue O) = 0 := by
    rw [hk, map_mul, res_C_ϖ hϖ, zero_mul]
  rw [map_mul] at h1
  exact dvd_of_res hϖ ((mul_eq_zero.1 h1).resolve_left hg)
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
