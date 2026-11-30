-- Prove2me | Theorems.hex_08.hex_ba.Thm_GlobalTheory_RedFun_baseChange_Phi
-- name    : GlobalTheory.RedFun.baseChange_Phi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:33:56.196235+00:00
-- url     : https://prove2.me/theorems/08bae620-7b1c-55d2-b601-ba0c50361874
-- title:
--   Red Fun: base Change Phi
-- statement:
--   The Red Fun construction uses the base Change Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L85-L90

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
variable {k G : Type} [Field k] [Group G] {Rk : Type} [CommRing Rk] [Algebra k Rk] {l n : ℕ} [NeZero n]
  {R : RingPG k l} {κ : k⸨X⸩ →+* Rk} {φ : Rk →ₐ[k] Rk} {a : G → (Rk →ₐ[k] Rk)} {g₀ : G} {ε : ZMod n → Rk}
  {Obj : Ob k G → Prop} {β : ∀ A : Ob k G, ZMod n → (Vc k A.m →+ Rk ⊗[k] (Fin A.m → k))}

theorem GlobalTheory.RedFun.baseChange_Phi {m m' : ℕ} (f : (Fin m → k) →ₗ[k] (Fin m' → k)) (y : Rk ⊗[k] (Fin m → k)) :
    f.baseChange Rk (Phi φ m y) = Phi φ m' (f.baseChange Rk y) := by sorry
