-- Prove2me | solution 1 for Formalism.L2.Host.IsMu0.mul_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:48.870397+00:00
-- url     : https://prove2.me/submissions/7d79b2e9-d425-4b4d-99d6-5cce8c5d2394

import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_c1.hex_c3.Thm_Formalism_L2_Host_HChar_UnrAt_levelLe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_b9.hex_c2.Thm_Formalism_L2_Host_HChar_HasInf_mul_triv
import Theorems.hex_14.hex_82.Thm_Formalism_L2_Host_HChar_HasInfQ_mul_triv
import Theorems.hex_b4.hex_f9.Thm_Formalism_L2_Host_PiBar_overP
import Theorems.hex_56.hex_49.Thm_Formalism_L2_Host_isUnitAt_nat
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
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R}
namespace Formalism.L2.Host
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
end Formalism.L2.Host
