-- Prove2me | solution 1 for GlobalTheory.JSW.Central.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:04:00.472654+00:00
-- url     : https://prove2.me/submissions/85441640-5f55-418b-9a36-5590df866535

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_0a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApplyScalar
import Theorems.hex_ec.hex_ad.Thm_GlobalTheory_JSW_Central_apply_scalar
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Central
namespace GlobalTheory.JSW.Central
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a) (ω : HChar E), π.HasCentChar ω → ∀ φ : Sm E a, (φ ∈ π.V ∨ φ.1 ∈ GlobalTheory.JSW.mspan π) → ∀ (z : Neutral.B1.Ideles E) (g : GA E a), φ.1 (GeneralLinearGroup.scalar (Fin a) z * g) = ((ω.1 z : ℂˣ) : ℂ) * φ.1 g :=
  fun E _ _ _ a π ω hω φ hφ z g => apply_scalar E a π ω hω φ hφ z g
end GlobalTheory.JSW.Central
