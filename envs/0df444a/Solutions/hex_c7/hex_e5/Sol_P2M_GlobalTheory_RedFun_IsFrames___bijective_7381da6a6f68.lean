-- Prove2me | solution 1 for P2M_GlobalTheory_RedFun_IsFrames___bijective_7381da6a6f68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:41:12.879158+00:00
-- url     : https://prove2.me/submissions/0135fbb2-9b14-4381-bb41-ad00f2f3e7e7

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFrames
import Theorems.hex_b4.hex_39.Thm_GlobalTheory_RedFun_IsFrames_exists_mod
import Theorems.hex_56.hex_4a.Thm_GlobalTheory_RedFun_IsFrames_unit_ne
import Theorems.hex_82.hex_c6.Thm_GlobalTheory_RedFun_Act_chr_one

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
namespace GlobalTheory.RedFun
namespace IsFrames
theorem _root_.solution (H : IsFrames R κ φ a g₀ ε Obj β) : Function.Bijective R.γ := by
  refine ⟨RingHom.injective R.γ.toRingHom, fun c => ?_⟩
  obtain ⟨D, -, hg⟩ := H.exists_mod (chr 1) H.obj_one
  obtain ⟨u, hu⟩ := H.unit 0
  have hinj := (H.frame _ H.obj_one 0).1
  have hγ : D.γ 0 u = u := hinj (by rw [hg, hu, Act_chr_one, H.ε_γ])
  have hu0 : u 0 ≠ 0 := by
    intro h0
    have : u = 0 := funext fun j => by rw [Subsingleton.elim j 0]; exact h0
    exact H.unit_ne 0 (by rw [← hu, this, map_zero])
  obtain ⟨x, hx⟩ := (D.γ_bij 0).2 (c • u)
  have hxu : x = (x 0 / u 0) • u := funext fun j => by
    rw [Subsingleton.elim j 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu0]
  rw [hxu, D.γ_semi, hγ] at hx
  refine ⟨x 0 / u 0, mul_right_cancel₀ hu0 ?_⟩
  exact congrFun hx 0
end IsFrames
end GlobalTheory.RedFun
