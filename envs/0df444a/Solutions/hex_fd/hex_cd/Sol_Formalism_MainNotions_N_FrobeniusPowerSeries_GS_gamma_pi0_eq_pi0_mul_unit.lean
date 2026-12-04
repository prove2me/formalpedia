-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.GS.gamma_pi0_eq_pi0_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:51:03.078413+00:00
-- url     : https://prove2.me/submissions/b643176b-06b7-492d-b8ed-84f66939a68e

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Theorems.hex_cb.hex_63.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_mem_36180636ef9b
import Theorems.hex_5a.hex_18.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_quot_mem
import Theorems.hex_24.hex_da.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit___qA_3176873f1f0d
import Theorems.hex_58.hex_1b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS___qA_mem_6e408e7290b1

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
variable (W : LocWach PD LL O v n)
variable {W}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.GS
theorem _root_.solution (hR : RD W) :
    ∃ w : (LetA O n)ˣ, (w : LetA O n) ∈ W.AΔ ∧ W.γA W.gam W.π₀ = W.π₀ * (1 + w * qA W) := by
  obtain ⟨-, -, ⟨w, hw⟩, -⟩ := id hR
  refine ⟨w, quot_mem W π₀qA_mem (isUnit_π₀qA hR) ?_, by linear_combination hw⟩
  have : W.π₀ * qA W * (w : LetA O n) = W.γA W.gam W.π₀ - W.π₀ := by rw [hw]; ring
  rw [this]
  exact W.AΔ.sub_mem (γA_mem W _ (π₀_mem W)) (π₀_mem W)
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
