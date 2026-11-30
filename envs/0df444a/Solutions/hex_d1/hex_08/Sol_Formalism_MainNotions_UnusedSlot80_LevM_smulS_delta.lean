-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevM.smulS_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:02:20.22214+00:00
-- url     : https://prove2.me/submissions/1c4f77c8-1768-4981-9e21-e829f06eaab3

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
import Theorems.hex_a8.hex_80.Thm_Formalism_MainNotions_UnusedSlot80_LevM_smulS_vanish_neg
import Theorems.hex_28.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_LevM_LB_delta
import Theorems.hex_f5.hex_35.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevM
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
variable {levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B)}
variable [IsDomain O]
variable {V : Type} [AddCommGroup V] [Module LL V]
omit [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevM
theorem _root_.solution (g : PowerSeries LL) (v : V) (r : ℤ) :
    smulS g (fun k : ℤ => if k = 0 then v else 0) r = (if 0 ≤ r then PowerSeries.coeff r.toNat g else 0) • v := by
  rcases lt_or_ge r 0 with h | h
  · rw [if_neg (by omega), zero_smul]
    exact smulS_vanish_neg (LB_delta v) g r h
  · rw [if_pos h, smulS_eq_sum (LB_delta v) g r (r.toNat + 1) (by omega), Finset.sum_eq_single r.toNat]
    · rw [if_pos (show r - ((r.toNat : ℕ) : ℤ) = 0 by omega)]
    · intro j _ hj; rw [if_neg (show r - (j : ℤ) ≠ 0 by omega), smul_zero]
    · intro hj; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hj
end Formalism.MainNotions.UnusedSlot80.LevM
