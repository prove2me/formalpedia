-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.AmbEx.nonempty_kapIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:41:11.971776+00:00
-- url     : https://prove2.me/submissions/59045708-c91a-4d87-bced-6aab978744a7

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_a6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoKGStatement
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexLinearExtensionOfTraceIsometryStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMemStatement
import Definitions.hex_b3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulIntegralAtSplitPrimeStatement
import Definitions.hex_6b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualLatticeStandardAtRationalPrimeStatement
import Definitions.hex_0f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeOverSplitNotMemConjStatement
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapSingleSpanAlgebraMapNumberFieldStatement
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteExtensionCapitulationComplexStatement
import Definitions.hex_c5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLatticeStatement
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Theorems.hex_bc.hex_3e.Thm_GlobalTheory_Mem_Col2_AmbEx_exists_gen_pow
import Theorems.hex_3a.hex_cf.Thm_GlobalTheory_Mem_Col2_AmbEx_exists_atP
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c4.hex_b0.Thm_GlobalTheory_T_exists_prime_over_split_not_mem_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Matrix
open scoped BigOperators
open GlobalTheory.Mem.Col2.AmbEx
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.Col2.AmbEx
theorem _root_.solution (γ₀ : Th.IsoK H (Tau R)) : Nonempty (Th.KapIn γ₀) := by
  classical
  have h2 : Th.SplitK H 2 := Or.inl rfl
  have hpp : ∀ p : ℕ, ∃ 𝔭 : HeightOneSpectrum (𝓞 H.K), p.Prime → Th.SplitK H p → (p : 𝓞 H.K) ∈ 𝔭.asIdeal := fun p => by
    by_cases h : p.Prime ∧ Th.SplitK H p
    · obtain ⟨𝔭, -, -, h1, -⟩ := GlobalTheory.T.exists_prime_over_split_not_mem_conj R H p h.1 h.2
      exact ⟨𝔭, fun _ _ => h1⟩
    · obtain ⟨𝔭, -⟩ := GlobalTheory.T.exists_prime_over_split_not_mem_conj R H 2 Nat.prime_two h2
      exact ⟨𝔭, fun a b => absurd ⟨a, b⟩ h⟩
  have hga : ∀ p : ℕ, ∃ γ : Th.IsoK H (Tau R), p.Prime → Th.SplitK H p → Th.AtP γ p := fun p => by
    by_cases h : p.Prime ∧ Th.SplitK H p
    · obtain ⟨γ, h1⟩ := exists_atP H p h.1 h.2
      exact ⟨γ, fun _ _ => h1⟩
    · exact ⟨γ₀, fun a b => absurd ⟨a, b⟩ h⟩
  choose pp hpp using hpp
  choose ga hga using hga
  choose pi hpi using fun p => exists_gen_pow (pp p)
  choose rt hrt using fun p => IsAlgClosed.exists_pow_nat_eq
    (H.φ₀ (((pi p : 𝓞 H.K) : H.K) : H.E) / H.φ₀ (H.conj (((pi p : 𝓞 H.K) : H.K) : H.E)))
    (n := 2 * classNumber H.K) (Nat.mul_pos two_pos (classNumber_pos H.K))
  exact ⟨⟨pp, hpp, pi, fun p _ _ => hpi p, ga, hga, rt, fun p _ _ => hrt p⟩⟩
end GlobalTheory.Mem.Col2.AmbEx
