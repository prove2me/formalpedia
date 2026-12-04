-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_projSide_down_cast_562e800a13ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:03:22.577531+00:00
-- url     : https://prove2.me/submissions/76bd8a80-cdbb-47af-b681-122d5c02387e

import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Definitions.hex_81.hex_c1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
import Theorems.hex_49.hex_67.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projSide_downTo_33adb0c17ea7
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7) (c : CentralCharacterOne D)
  (χ0 : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] ℂ) (h0 : χ0 ⟨D.ntypes.e0, c.cen⟩ = 0)
  (hm : D.R.m ≠ 0) {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
local notation "PS" => (projSide D c χ0 h0 hm b a n1 hn h1)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (μ) : ∀ (j : ℕ) (h : j ≠ 0),
    (PS).downTo μ j ∘ₗ (castTop EE (En a) j h).symm.toLinearEquiv.toLinearMap = prB b a (hn.trans h1)
  | 0, h => absurd rfl h
  | k + 1, _ => by
    rw [projSide_downTo]; rfl
end Formalism.BasicNotions.Examples₂.NZ
