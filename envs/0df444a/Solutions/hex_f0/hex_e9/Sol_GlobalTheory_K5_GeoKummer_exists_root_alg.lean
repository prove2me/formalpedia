-- Prove2me | solution 1 for GlobalTheory.K5.GeoKummer.exists_root_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:02:55.313556+00:00
-- url     : https://prove2.me/submissions/e6049952-d30b-4358-a433-ad9e4d2085b3

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDRootTwist
import Definitions.hex_be.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionKaehlerSpanDlogIndepStatement
import Definitions.hex_3b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmulKaehlerDReparametrizationEqStatement
import Definitions.hex_04.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleValueExpansionEqLogDerivSmul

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
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.GeoKummer
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.GeoKummer
theorem _root_.solution (hΩ : IsClo p Ω) {e : Ω} (he : IsIntegral (O0 p) e) (hea : IsAlgZp p e)
    (N : ℕ) (hN : 0 < N) : ∃ y : Ω, y ^ N = e ∧ IsIntegral (O0 p) y ∧ IsAlgZp p y := by
  haveI := hΩ.clo
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq e hN
  refine ⟨y, hy, IsIntegral.of_pow hN (hy ▸ he), ?_⟩
  obtain ⟨P, hP, hPe⟩ := hea
  refine ⟨P.comp (X ^ N), ?_, ?_⟩
  · intro h0
    rw [comp_eq_zero_iff] at h0
    rcases h0 with h0 | ⟨-, h1⟩
    · exact hP h0
    · have := congrArg natDegree h1
      rw [natDegree_X_pow, natDegree_C] at this
      omega
  · rw [Polynomial.map_comp, Polynomial.aeval_comp]
    simpa [hy] using hPe
end GlobalTheory.K5.GeoKummer
