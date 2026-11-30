-- Prove2me | solution 1 for GlobalTheory.DerExt.traceDerivationFirstApprox_add_isInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:09:09.80526+00:00
-- url     : https://prove2.me/submissions/748d4e85-44af-48b7-b5ad-2df1bb246846

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationModIntegralExtensionPCube
import Theorems.hex_cb.hex_84.Thm_GlobalTheory_KumDlog_int_congr
import Theorems.hex_9d.hex_d3.Thm_GlobalTheory_KumDlog_int_mul
import Theorems.hex_4c.hex_7a.Thm_GlobalTheory_KumDlog_int_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DerExt
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {ι : Type} [Fintype ι]
variable {B C : Subalgebra (O0 p) Ω} {u v : ι → Ω} {tr : Ω → Ω} {d : Ω → Ω}
namespace GlobalTheory.DerExt
theorem _root_.solution (h : DualData B C u v tr) (hd : IsDer B d) {x y : Ω} (hx : x ∈ C) (hy : y ∈ C) :
    IsInt p (D0 u v tr d (x + y) - D0 u v tr d x - D0 u v tr d y) := by
  obtain ⟨_, hCi, hu, hv, htr, hadd, -⟩ := h
  refine int_congr (int_sum Finset.univ _ fun k _ => int_mul (hCi _ (hu k))
    (hd.1 _ (htr _ (C.mul_mem (hv k) hx)) _ (htr _ (C.mul_mem (hv k) hy)))) ?_
  simp only [D0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_add, hadd _ (C.mul_mem (hv k) hx) _ (C.mul_mem (hv k) hy)]; ring
end GlobalTheory.DerExt
