-- Prove2me | solution 1 for GlobalTheory.HCCommF.aflipG_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:18:54.441408+00:00
-- url     : https://prove2.me/submissions/e8b01247-ce35-41e1-a9cd-a1153baf60fc

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_55.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBilinCyclic
import Definitions.hex_96.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLComm
import Theorems.hex_75.hex_2c.Thm_GlobalTheory_HCCommF_aflip_similar
import Theorems.hex_1c.hex_8a.Thm_GlobalTheory_HCCommF_aflipG_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCCommF
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.HCCommF
theorem _root_.solution {n : ℕ} (x : GL (Fin n) F) : ∃ p : GL (Fin n) F, aflipG x = p * x * p⁻¹ := by
  obtain ⟨P, hP, h⟩ := aflip_similar (x : Matrix (Fin n) (Fin n) F)
  refine ⟨hP.unit, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  exact Units.ext (by simp only [Units.val_mul, aflipG_coe, IsUnit.unit_spec, h])
end GlobalTheory.HCCommF
