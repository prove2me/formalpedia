-- Prove2me | solution 1 for Formalism.MainNotions.J.isBr_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:31:48.378742+00:00
-- url     : https://prove2.me/submissions/4442cbf0-8b3b-41ff-b4a4-d9b533dd6518

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLd
import Theorems.hex_bc.hex_6b.Thm_Formalism_MainNotions_J_del_int
import Theorems.hex_15.hex_f3.Thm_Formalism_MainNotions_J_del_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
namespace Formalism.MainNotions.J
theorem _root_.solution {n N : ℕ} {h : n + 1 = N} {lam : DomWeight N} {sg : DomWeight n}
    {br br' : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ}
    (hbr : IsBr h lam sg br) (e : Set.EqOn br' br (delSq ℂ N lam : Set _)) :
    IsBr h lam sg br' := by
  obtain ⟨h1, h2, ⟨f3, hf3, h3⟩, h4, h5, h6⟩ := hbr
  have e1 : ∀ f ∈ delSq ℂ N lam, br' f = br f := fun f hf => e hf
  have e2 : ∀ f0 ∈ delSq ℤ N lam, br' (MvPolynomial.map (Int.castRingHom ℂ) f0) =
      br (MvPolynomial.map (Int.castRingHom ℂ) f0) := fun f0 hf => e (del_int lam f0 hf)
  have e3 : ∀ (g : GL (Fin n) ℂ), ∀ f0 ∈ delSq ℂ N lam, br' (sqAct ℂ N lam (embGL ℂ n N h g) f0) =
      br (sqAct ℂ N lam (embGL ℂ n N h g) f0) := fun g f0 hf => e (del_stable lam _ f0 hf)
  have e4 : ∀ (a : ℂˣ), ∀ f0 ∈ delSq ℂ N lam, br' (sqAct ℂ N lam (lastGL ℂ N a) f0) =
      br (sqAct ℂ N lam (lastGL ℂ N a) f0) := fun a f0 hf => e (del_stable lam _ f0 hf)
  refine ⟨fun f hf => ?_, fun f hf => ?_, ⟨f3, hf3, ?_⟩, fun g f hf => ?_, fun a f hf => ?_, fun f hf => ?_⟩
  · rw [e2 f hf]; exact h1 f hf
  · rw [e1 f hf]; exact h2 f hf
  · rw [e1 f3 hf3]; exact h3
  · rw [e3 g f hf, e1 f hf]; exact h4 g f hf
  · rw [e4 a f hf, e1 f hf]; exact h5 a f hf
  · rw [e1 f hf]; exact h6 f hf
end Formalism.MainNotions.J
