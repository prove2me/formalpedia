-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_SatW_UPi__pow_6a9178e6a578
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:22:22.947732+00:00
-- url     : https://prove2.me/submissions/34fc3121-d49d-42e2-8a93-9303d5ffb6d7

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_d4.hex_9a.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_add_p
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.UnusedSlot80.SatW
theorem _root_.solution (W : LocWach PD LL O v n)
    (h3 : ∃ w : (LetA O n)ˣ, W.π₀ = (w : LetA O n) * letπ ^ (PD.p - 1))
    (h6 : ∃ w : (LetA O n)ˣ, W.φA W.π₀ = (w : LetA O n) * W.π₀ * (W.π₀ + ((PD.p : ℕ) : LetA O n)) ^ (PD.p - 1))
    (s : ℕ) : UPi PD.p ((W.φA ^ s) W.π₀) := by
  obtain ⟨w, hw⟩ := h6
  induction s with
  | zero =>
    rw [pow_zero, AlgHom.one_apply]
    obtain ⟨w0, hw0⟩ := h3
    exact ⟨w0, PD.p - 1, 0, by rw [hw0, mul_zero, add_zero]⟩
  | succ s ih =>
    rw [pow_succ, AlgHom.mul_apply, hw, map_mul, map_mul, map_pow, map_add, map_natCast]
    obtain ⟨w', hw'⟩ := w.isUnit.map (W.φA ^ s)
    rw [← hw']
    exact ((UPi.unit _ w').mul ih).mul (ih.add_p.pow _)
end Formalism.MainNotions.UnusedSlot80.SatW
