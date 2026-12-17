-- Prove2me | solution 1 for GlobalTheory.BadPt.isAdapted_of_le_dualSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:12:42.990098+00:00
-- url     : https://prove2.me/submissions/79590a3a-f264-44d6-a098-8803326907a8

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplectic
import Theorems.hex_d8.hex_54.Thm_GlobalTheory_BadPt_TwoLagr_adapted
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.BadPt
namespace GlobalTheory.BadPt
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (H : Type 1) [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H] [Module.Finite K H] (β : LinearMap.BilinForm K H) (F C : Submodule K H) (Λ : Submodule R H), Function.Injective β → (∀ s w, β s w = - β w s) → IsLagr β F → IsLagr β C → Λ.FG → IsAdapted β F (Λ ⊓ F.restrictScalars R) Λ → Λ ≤ β.dualSubmodule (Λ ⊓ C.restrictScalars R) → IsAdapted β C (Λ ⊓ C.restrictScalars R) Λ :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hβ hs hF hC hΛ h hle => TwoLagr.adapted hβ hs hF hC hΛ h hle
end GlobalTheory.BadPt
