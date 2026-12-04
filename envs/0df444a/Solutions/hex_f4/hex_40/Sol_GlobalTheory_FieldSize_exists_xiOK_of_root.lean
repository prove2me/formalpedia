-- Prove2me | solution 1 for GlobalTheory.FieldSize.exists_xiOK_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:38.2496+00:00
-- url     : https://prove2.me/submissions/5550b283-e244-421b-97e9-0e910822a722

import Mathlib
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_de.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesRingOfIntegersFull
import Definitions.hex_17.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFOAssembledIff
import Definitions.hex_6e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesHasRootOfUnity
import Definitions.hex_a3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesTypeNormsPrincipal
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmCurveTorsionDefinedOverOfWeberValues
import Definitions.hex_43.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowMemRatOneSupCongOne
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_NormOneChar_exists_xi
import Theorems.hex_24.hex_47.Thm_GlobalTheory_NormOneChar_mem_of_pow_eq_one
import Theorems.hex_7d.hex_ae.Thm_GlobalTheory_NormOneChar_tame_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2
open scoped IntermediateField
namespace GlobalTheory.FieldSize
theorem _root_.solution (D : D7) (p : ℕ) (hp : p = D.host.pde ∨ p = D.host.pde')
    (h : Complex.exp (2 * Real.pi * Complex.I / (xiOrd D.host (D.host.g 0 * D.host.g 1 * p) : ℕ)) ∈ FO D) :
    ∃ xi, XiOK D p xi := by
  have hp0 : 0 < p := by
    rcases hp with rfl | rfl
    exacts [D.host.pde_prime.pos, D.host.pde'_prime.pos]
  have hN : 0 < D.host.g 0 * D.host.g 1 * p :=
    Nat.mul_pos (Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos) hp0
  obtain ⟨xi, m, hm, a1, a2, a3, a4, -⟩ := GlobalTheory.NormOneChar.exists_xi D p hp
  have hI : Ideal.span {((D.host.g 0 * D.host.g 1 * p : ℕ) : 𝓞 D.host.E)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 hN.ne'
  have : Finite (𝓞 D.host.E ⧸ Ideal.span {((D.host.g 0 * D.host.g 1 * p : ℕ) : 𝓞 D.host.E)}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hI
  have ho : 0 < xiOrd D.host (D.host.g 0 * D.host.g 1 * p) :=
    Nat.mul_pos (Nat.mul_pos two_pos (classNumber_pos _)) Nat.card_pos
  refine ⟨xi, a1, a2, a3, ⟨m, hm, a4⟩, fun x hn => GlobalTheory.NormOneChar.mem_of_pow_eq_one ho h ?_⟩
  rw [← Units.val_pow_eq_pow_val]
  exact congrArg Units.val (GlobalTheory.NormOneChar.tame_pow_eq_one D _ xi hN a1 a2 x hn)
end GlobalTheory.FieldSize
