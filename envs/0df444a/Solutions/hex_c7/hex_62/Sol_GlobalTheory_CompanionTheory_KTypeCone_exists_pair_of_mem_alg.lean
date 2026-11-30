-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.exists_pair_of_mem_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:32:04.176163+00:00
-- url     : https://prove2.me/submissions/d444204d-fd64-44b8-9ea2-f670b0cf068d

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_6c.hex_d9.Thm_GlobalTheory_CompanionTheory_KTypeCone_first_generator_mem_pair_algebra
import Theorems.hex_4b.hex_c6.Thm_GlobalTheory_CompanionTheory_KTypeCone_second_generator_mem_pair_algebra
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
variable {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution {a : Module.End ℂ V} (ha : a ∈ alg E1 E2) :
    ∃ a2 : Module.End ℂ W, (a, a2) ∈ pairAlg E1 E2 F1 F2 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl | rfl⟩ := hx
    · exact ⟨_, first_generator_mem_pair_algebra a b⟩
    · exact ⟨_, second_generator_mem_pair_algebra a b⟩
  | algebraMap r => exact ⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨x2, hx⟩ := hx
    obtain ⟨y2, hy⟩ := hy
    exact ⟨x2 + y2, add_mem hx hy⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x2, hx⟩ := hx
    obtain ⟨y2, hy⟩ := hy
    exact ⟨x2 * y2, mul_mem hx hy⟩
end GlobalTheory.CompanionTheory.KTypeCone
