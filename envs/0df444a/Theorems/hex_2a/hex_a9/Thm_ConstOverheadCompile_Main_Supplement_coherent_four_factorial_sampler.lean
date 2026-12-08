-- Prove2me | Theorems.hex_2a.hex_a9.Thm_ConstOverheadCompile_Main_Supplement_coherent_four_factorial_sampler
-- name    : ConstOverheadCompile.Main.Supplement.coherent_four_factorial_sampler
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-08T03:49:02.509402+00:00
-- url     : https://prove2.me/theorems/2aa93b4a-6d23-538e-80e2-469749d93768
-- title:
--   Coherent four-factorial sampler with normalized garbage
-- statement:
--   A unitary Clifford+T circuit with O(K log(K+1)) gates and wires has an all-zero heralded branch whose label amplitudes are the square roots of the four-factorial sampler probabilities and whose conditional garbage states have unit norm.
-- source:
--   Supporting theorem for Lemma 12, Appendix C.2.

import Mathlib
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels

namespace ConstOverheadCompile.Main.Supplement
open QAlgorithms ConstOverheadCompile.Main AppendixModels in
theorem coherent_four_factorial_sampler :
    ∃ C : ℕ, ∀ K : ℕ, 1≤K →
      ∃ (r a : ℕ) (W : Circuit CliffordT ((kWidth K+r)+a))
        (g : Fin (K+1) → EuclideanSpace ℂ (Qubits r)),
        r≤C*K*kWidth K ∧ a≤C*K*kWidth K ∧ W.size≤C*K*kWidth K ∧
        (∀ k, ‖g k‖=1) ∧
        projZero (act W.unitary (zeroKet ((kWidth K+r)+a))) =
          ∑ k : Fin (K+1), (Real.sqrt (((samplerEta K:ℝ)/3)^4*4^k.val/(k.val.factorial:ℝ)):ℂ) • kTensor (kWidth K) k (g k) := by sorry
end ConstOverheadCompile.Main.Supplement
