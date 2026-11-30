-- Prove2me | solution 1 for UnitaryThetaMoves.hn_of_idx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:09.771911+00:00
-- url     : https://prove2.me/submissions/f7a085b2-1ec9-46e1-90ff-bc2a5f4a4c07

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
namespace UnitaryThetaMoves
theorem _root_.solution {V : Type*} [Fintype V] (M₀ M₀' : ℕ) (Q : V → ℕ) (a a' : V → ℤ) (nv : V → ℕ)
    (hpos : ∀ v, 0 ≤ idxExp M₀ M₀' (a v) (a' v))
    (hnv : ∀ v, nv v = Q v ^ (idxExp M₀ M₀' (a v) (a' v)).toNat) :
    (((∏ v, nv v : ℕ)) : C) = ∏ v, (Q v : C) ^ idxExp M₀ M₀' (a v) (a' v) := by
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hnv v, Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (hpos v)]
end UnitaryThetaMoves
