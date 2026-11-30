-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_q__00221f5311f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:04:21.144958+00:00
-- url     : https://prove2.me/submissions/ff405652-e1c2-400e-acd9-dcbb2080b09b

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Theorems.hex_ac.hex_12.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_lemGB_X_cancel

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution :
    ∃ w : PowerSeries O, W.q₀ = PowerSeries.X ^ (PD.p - 1) + ((PD.p : ℕ) : PowerSeries O) * w := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq PD.hp (1 : PowerSeries O) PowerSeries.X
  refine ⟨r, lemGB_X_cancel _ _ ?_⟩
  have hXp : (PowerSeries.X : PowerSeries O) ^ PD.p = PowerSeries.X * PowerSeries.X ^ (PD.p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel PD.hp.one_lt.le]
  rw [W.q₀_def, hr, hXp]
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries
