-- Prove2me | solution 1 for GlobalTheory.qdet_frame_coeff_mem_invAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:31.469568+00:00
-- url     : https://prove2.me/submissions/5d1028da-f1e5-4b1b-b754-281971feca40

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_88.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemSubmoduleOfComplexPolyValuesMemStatement
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuantumDetCentralCoeffsConj
import Theorems.hex_04.hex_40.Thm_GlobalTheory_CapFrame_qdet_frame_mem_invAlg
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_da.Thm_GlobalTheory_T_coeff_mem_submodule_of_complex_poly_values_mem
import Theorems.hex_e5.hex_3b.Thm_GlobalTheory_qdet_polyMap_monic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.TorFin Formalism.REAL
open GlobalTheory.CapFrame
namespace GlobalTheory
theorem _root_.solution : ∀ (n : ℕ) (A : Type) [Ring A] [Algebra ℂ A]
    (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A), IsLieRep ρ → ∀ P P' : Matrix (Fin n) (Fin n) ℂ, P * P' = 1 →
    ∃ c : ℕ → A, c n = 1 ∧ (∀ k ≤ n, c k ∈ invAlg ρ) ∧
      ∀ u : ℂ, Formalism.REAL.qdet (fun a b => ρ (P * Matrix.single a b 1 * P')) u =
        ∑ k ∈ Finset.range (n + 1), u ^ k • c k := by
  intro n A _ _ ρ hρ P P' h
  obtain ⟨c, hcn, hc⟩ := GlobalTheory.qdet_polyMap_monic A n (fun a b => ρ (P * Matrix.single a b 1 * P'))
  refine ⟨c, hcn, fun k hk => ?_, hc⟩
  have hS : ∀ u : ℂ, ∑ k ∈ Finset.range (n + 1), u ^ k • c k ∈ Subalgebra.toSubmodule (invAlg ρ) := by
    intro u
    rw [← hc u]
    exact qdet_frame_mem_invAlg ρ hρ P P' h u
  exact GlobalTheory.T.coeff_mem_submodule_of_complex_poly_values_mem A (Subalgebra.toSubmodule (invAlg ρ)) (n + 1) c hS k (Nat.lt_succ_of_le hk)
end GlobalTheory
