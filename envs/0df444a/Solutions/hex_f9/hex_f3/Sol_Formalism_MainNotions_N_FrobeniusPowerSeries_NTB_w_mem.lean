-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.NTB.w_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:53:05.5581+00:00
-- url     : https://prove2.me/submissions/dedd26d3-c08f-4880-a6d0-555d2f947553

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_43.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCrystalline
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_48.hex_93.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit_qA
import Theorems.hex_1f.hex_8a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_qA_mem
import Theorems.hex_5a.hex_18.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_quot_mem
import Theorems.hex_bf.hex_b7.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__pow_mem_5da806aa3c9a
import Theorems.hex_98.hex_ac.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit____b36b6b6d04ad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
theorem _root_.solution (hR : GS.RD W) : ∃ w ∈ W.AΔ, W.φA W.π₀ = w * W.π₀ * qA W ^ (PD.p - 1) := by
  obtain ⟨-, ⟨w, hw⟩, -⟩ := id hR
  refine ⟨w, GS.quot_mem W (c := W.π₀ * qA W ^ (PD.p - 1))
    (W.AΔ.mul_mem (GS.π₀_mem W) (W.AΔ.pow_mem (GS.qA_mem W) _)) ?_ ?_, by rw [hw]⟩
  · rw [map_mul, map_pow]
    exact (GS.isUnit_π₀ hR).mul ((GS.isUnit_qA hR).pow _)
  · have e : W.π₀ * qA W ^ (PD.p - 1) * (w : LetA O n) = W.φA W.π₀ := by rw [hw]; ring
    rw [e]
    have := GS.φpow_mem W 1 (GS.π₀_mem W)
    rwa [pow_one] at this
end Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
