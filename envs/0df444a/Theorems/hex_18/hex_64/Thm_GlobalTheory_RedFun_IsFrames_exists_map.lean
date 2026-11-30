-- Prove2me | Theorems.hex_18.hex_64.Thm_GlobalTheory_RedFun_IsFrames_exists_map
-- name    : GlobalTheory.RedFun.IsFrames.exists_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:33:57.413059+00:00
-- url     : https://prove2.me/theorems/186477bf-ac14-57ee-a3ba-46a814e236f2
-- title:
--   Is Frames: exists map
-- statement:
--   The Is Frames construction uses the exists map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsExactFunctorPhiGammaOfFrames.lean#L153-L162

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

theorem GlobalTheory.RedFun.IsFrames.exists_map (H : IsFrames R κ φ a g₀ ε Obj β) (A B : Ob k G)
    (f : (Fin A.m → k) →ₗ[k] (Fin B.m → k)) (i : ZMod n) :
    ∃ u : Vc k A.m →ₗ[k⸨X⸩] Vc k B.m, Obj A → Obj B → IsHom A B f →
      ∀ x, β B i (u x) = f.baseChange Rk (β A i x) := by sorry
