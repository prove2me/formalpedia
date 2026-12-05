-- Prove2me | solution 1 for GlobalTheory.ThetaGLSub.SumProper.mk_om
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:21:34.991667+00:00
-- url     : https://prove2.me/submissions/9ceaa02e-4d4a-4440-bc32-d6f1f88ebbcf

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBoundedStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
import Theorems.hex_58.hex_26.Thm_GlobalTheory_SplitWeil_Model_om_mem_SB
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_SplitWeil_Model_om_mul
import Theorems.hex_6c.hex_d7.Thm_GlobalTheory_ThetaGLSub_SumProper_mem_res
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_ThetaGLSub_SumProper_rhoQ_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.ThetaGLSub
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLSub.SumProper
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
variable {χ : GL (Fin n) k →* ℂˣ}
theorem solution {M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)} (hM : IsSub χ M) (g : GL (Fin m) k)
    (h : GL (Fin n) k) (Φ Φ' : SB (Matrix (Fin n) (Fin m) k))
    (hΦ : (Φ' : Matrix (Fin n) (Fin m) k → ℂ) = om 1 g h Φ) :
    (res M).mkQ Φ' = (χ h : ℂ) • rhoQ M hM.2.2 g ((res M).mkQ Φ) := by
  rw [rhoQ_mk, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_res]
  have e1 : om 1 g h (Φ : Matrix (Fin n) (Fin m) k → ℂ) =
      om 1 (1 : GL (Fin m) k) h (om 1 g (1 : GL (Fin n) k) Φ) := by
    have := Model.om_mul (1 : kˣ →* ℂˣ) (1 : GL (Fin m) k) g h 1 (Φ : Matrix (Fin n) (Fin m) k → ℂ)
    rwa [one_mul, mul_one] at this
  have hmem : om 1 (1 : GL (Fin m) k) h (om 1 g (1 : GL (Fin n) k) Φ) -
      (χ h : ℂ) • om 1 g (1 : GL (Fin n) k) (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ aug m χ :=
    Submodule.subset_span ⟨h, _, Model.om_mem_SB 1 g 1 Φ.2, rfl⟩
  have := hM.1 hmem
  simpa [hΦ, e1] using this
