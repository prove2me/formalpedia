-- Prove2me | solution 1 for GlobalTheory.BoxSchwartz.boxFun_mem_schA_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:14.787278+00:00
-- url     : https://prove2.me/submissions/85880535-645a-419e-b513-9e000b15b79b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductSchwartzAdelic
import Theorems.hex_7d.hex_65.Thm_GlobalTheory_SchwartzBox_boxFun_mem_schA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.BoxSchwartz
namespace GlobalTheory.BoxSchwartz
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (κ κ' : Type) [Fintype κ] [Fintype κ'] (Φ₁ : (κ → AF F) → ℂ) (Φ₂ : (κ' → AF F) → ℂ),
    Φ₁ ∈ schA F κ → Φ₂ ∈ schA F κ' → boxFun Φ₁ Φ₂ ∈ schA F (κ ⊕ κ') := by
  intro F _ _ κ κ' _ _ Φ₁ Φ₂ h₁ h₂
  exact GlobalTheory.SchwartzBox.boxFun_mem_schA F κ κ' Φ₁ h₁ Φ₂ h₂
end GlobalTheory.BoxSchwartz
