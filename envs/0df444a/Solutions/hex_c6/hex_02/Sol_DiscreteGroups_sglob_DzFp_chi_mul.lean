-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.chi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:21.252378+00:00
-- url     : https://prove2.me/submissions/ad94474e-8109-48e4-a72a-1218b5f7a71a

import Mathlib
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Definitions.hex_ef.hex_5b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpVec
import Theorems.hex_07.hex_0c.Thm_DiscreteGroups_sglob_DzFp_exists_ne_zero_of_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module ℂ V]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution {n : ℕ} {ψ : AddChar k Circle} {ρ : Representation ℂ (GL (Fin n) k) V} {l : Module.Dual ℂ V}
    (hl : IsFunctional ψ ρ l) (h0 : l ≠ 0) {u u' : GL (Fin n) k} (hu : u ∈ unipB k (Fin n))
    (hu' : u' ∈ unipB k (Fin n)) :
    (ψ (superDiag (u * u')) : ℂ) = ψ (superDiag u) * ψ (superDiag u') := by
  obtain ⟨v, hv⟩ := exists_ne_zero_of_ne h0
  have e1 := hl (u * u') (mul_mem hu hu') v
  rw [map_mul, Module.End.mul_apply, hl u hu, hl u' hu'] at e1
  have : ((ψ (superDiag (u * u')) : ℂ) - ψ (superDiag u) * ψ (superDiag u')) * l v = 0 := by
    rw [sub_mul, ← e1]; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hv)
end DiscreteGroups.sglob.DzFp
