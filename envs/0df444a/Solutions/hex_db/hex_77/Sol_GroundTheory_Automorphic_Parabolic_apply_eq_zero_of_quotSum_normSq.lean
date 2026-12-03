-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.apply_eq_zero_of_quotSum_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:28.050855+00:00
-- url     : https://prove2.me/submissions/ca03fc3b-1be0-4200-a326-7ac290e095b2

import Mathlib
import Definitions.hex_51.hex_eb.Def_GroundTheory_AutomorphicForms_CuspidalSplittingCoeff
import Definitions.hex_bd.hex_39.Def_GroundTheory_AutomorphicForms_CuspidalSplittingPositivity
import Theorems.hex_0c.hex_a1.Thm_GroundTheory_Automorphic_Parabolic_quotSum_eq_zero_of_nonneg
import Theorems.hex_69.hex_6b.Thm_GroundTheory_Automorphic_Parabolic_twVec_one
import Theorems.hex_e5.hex_4f.Thm_GroundTheory_Automorphic_Parabolic_normSq_twVec_rightInv
import Theorems.hex_3a.hex_5d.Thm_GroundTheory_Automorphic_Parabolic_finite_support_normSq_twVec
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3b.hex_9f.Thm_GroundTheory_Automorphic_Parabolic_apply_out_mk
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology ComplexConjugate
open scoped Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
  {ω : GL (Fin n) F → ℂ}
variable (hπ : IsSmooth π) (hsc : IsSupercuspidal π) (hωπ : HasCentralChar π ω) {v : V}
  (hv : v ≠ 0) {K : Subgroup (GL (Fin n) F)} (hKo : IsOpen (K : Set (GL (Fin n) F)))
  {f : Module.Dual ℂ V} (hf : ∀ k ∈ K, ∀ x, f (π k x) = f x)
include hπ hsc hωπ hv hKo hf
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {x : V} (hx : x ∈ fixedVectors π K)
    (hK : ∀ k ∈ K, normChar ω k = 1)
    (h0 : quotSum (centerSup K) (fun g => ‖f (twVec π ω x g)‖ ^ 2) = 0) : f x = 0 := by
  have h1 := quotSum_eq_zero_of_nonneg (fun g => by positivity)
    (finite_support_normSq_twVec hπ hsc hKo hf x) h0 (QuotientGroup.mk 1)
  rw [apply_out_mk (Φ := fun g => ‖f (twVec π ω x g)‖ ^ 2)
    (normSq_twVec_rightInv hωπ hv hx hK), twVec_one hωπ hv] at h1
  simpa using h1
end GroundTheory.Automorphic.Parabolic
