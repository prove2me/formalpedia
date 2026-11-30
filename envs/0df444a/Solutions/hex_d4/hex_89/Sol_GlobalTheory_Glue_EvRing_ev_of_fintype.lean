-- Prove2me | solution 1 for GlobalTheory.Glue.EvRing.ev_of_fintype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:49.422424+00:00
-- url     : https://prove2.me/submissions/796be295-3b8b-483f-a5d2-58e5d621d02a

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvRing
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.Glue.EvRing
theorem _root_.solution {ι : Type} [Fintype ι] (ψ : O0 p →+* Ω) (c : ℤ → Ω) (x x' : Ω) (e : ι → Ω)
    (a : ι → Lau p) (he : ∀ t, IsInt p (e t) ∧ IsAlgZp p (e t))
    (hc : ∀ r, c r = ∑ t, e t * zp Ω ((a t).coeff r))
    (hx : x = ∑ t, e t * ψ (algebraMap (Lau p) (O0 p) (a t)))
    (hx' : x' = ∑ t, e t * ψ (algebraMap (Lau p) (O0 p) (thL (a t)))) : Ev ψ c x x' := by
  let σ := Fintype.equivFin ι
  refine ⟨Fintype.card ι, e ∘ σ.symm, a ∘ σ.symm, fun t => he _, fun r => ?_, ?_, ?_⟩
  · rw [hc r]; exact (Equiv.sum_comp σ.symm (fun t => e t * zp Ω ((a t).coeff r))).symm
  · rw [hx]; exact (Equiv.sum_comp σ.symm (fun t => e t * ψ (algebraMap (Lau p) (O0 p) (a t)))).symm
  · rw [hx']; exact (Equiv.sum_comp σ.symm (fun t => e t * ψ (algebraMap (Lau p) (O0 p) (thL (a t))))).symm
end GlobalTheory.Glue.EvRing
