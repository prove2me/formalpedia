-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.IsMu0.mul_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:17:48.661282+00:00
-- url     : https://prove2.me/submissions/5976ff28-6577-472a-a70f-8751bdeee066

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_f3.hex_e2.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_levelLe
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_00.hex_84.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_mul_triv
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_mul_triv
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_Mem_Chr_PiBar_overP
import Theorems.hex_ee.hex_e1.Thm_GlobalTheory_Mem_Chr_isUnitAt_nat
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R}
namespace GlobalTheory.Mem.Chr
namespace IsMu0
theorem _root_.solution {P : PiBar H} {W : Omg H} {e : R.Psi → ℚ} {j : ℕ} {χ ξ : HChar H.E}
    (h : IsMu0 P W e j χ) (hξ : IsClsF H ξ) : IsMu0 P W e j (χ * ξ) where
  unitary := h.unitary.mul hξ.unitary
  triv := h.triv.mul hξ.triv
  inf := h.inf.mul_triv hξ.inf
  unr v hv := (h.unr v hv).mul (hξ.unr v)
  tame v := (h.tame v).mul ((hξ.unr v).levelLe 1)
  atg k w hw a ha x hx := by
    have h1 : ξ.locK w x = 1 := hξ.unr w _ (isUnitAt_nat (P.overP hw) ha hx)
    show χ.locK w x * ξ.locK w x = _
    rw [h1, mul_one, h.atg k w hw a ha x hx]
end IsMu0
end GlobalTheory.Mem.Chr
