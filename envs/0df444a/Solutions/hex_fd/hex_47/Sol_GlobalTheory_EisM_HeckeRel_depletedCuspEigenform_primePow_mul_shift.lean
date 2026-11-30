-- Prove2me | solution 1 for GlobalTheory.EisM.HeckeRel.depletedCuspEigenform_primePow_mul_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:22:01.707336+00:00
-- url     : https://prove2.me/submissions/9140941e-94b7-41ee-ba49-4ad99c2ea59b

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelations
import Theorems.hex_41.hex_4c.Thm_GlobalTheory_EisM_HeckeRel_pow_rec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.HeckeRel
variable {k N : ℕ} {χ : DirichletCharacter ℂ N} {g : ℕ → ℂ}
namespace GlobalTheory.EisM.HeckeRel
theorem _root_.solution (h : Prim k N χ g) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∀ a d : ℕ, g (p ^ a) * g (p ^ (a + d)) =
      ∑ i ∈ Finset.range (a + 1), (χ p * (p : ℂ) ^ (k - 1)) ^ i * g (p ^ (2 * a + d - 2 * i)) := by
  set F : ℂ := χ p * (p : ℂ) ^ (k - 1) with hF
  have hrec : ∀ e : ℕ, g p * g (p ^ (e + 1)) = g (p ^ (e + 2)) + F * g (p ^ e) := by
    intro e; rw [pow_rec h hp hpN e]; ring
  suffices H : ∀ a, (∀ d, g (p ^ a) * g (p ^ (a + d)) =
      ∑ i ∈ Finset.range (a + 1), F ^ i * g (p ^ (2 * a + d - 2 * i))) ∧
      (∀ d, g (p ^ (a + 1)) * g (p ^ (a + 1 + d)) =
      ∑ i ∈ Finset.range (a + 1 + 1), F ^ i * g (p ^ (2 * (a + 1) + d - 2 * i))) from fun a => (H a).1
  intro a
  induction a with
  | zero =>
    refine ⟨fun d => by simp [h.one], fun d => ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have e1 : 2 * (0 + 1) + d - 2 * 0 = d + 2 := by omega
    have e2 : 2 * (0 + 1) + d - 2 * 1 = d := by omega
    have e3 : 0 + 1 + d = d + 1 := by omega
    rw [e1, e2, e3, zero_add, pow_one, hrec d]
    simp
  | succ a ih =>
    refine ⟨ih.2, fun d => ?_⟩
    have hl : g (p ^ (a + 1 + 1)) * g (p ^ (a + 1 + 1 + d)) =
        g p * (g (p ^ (a + 1)) * g (p ^ (a + 1 + (d + 1)))) - F * (g (p ^ a) * g (p ^ (a + (d + 2)))) := by
      have e1 : a + 1 + 1 + d = a + 1 + (d + 1) := by omega
      have e2 : a + 1 + 1 + d = a + (d + 2) := by omega
      rw [pow_rec h hp hpN a]
      rw [show a + 1 + 1 + d = a + 1 + (d + 1) by omega]
      rw [show a + 1 + (d + 1) = a + (d + 2) by omega]
      ring
    rw [hl, ih.2 (d + 1), ih.1 (d + 2), Finset.mul_sum, Finset.mul_sum]
    have key : ∀ i ∈ Finset.range (a + 1 + 1), g p * (F ^ i * g (p ^ (2 * (a + 1) + (d + 1) - 2 * i))) =
        F ^ i * g (p ^ (2 * (a + 1 + 1) + d - 2 * i)) + F * (F ^ i * g (p ^ (2 * a + (d + 2) - 2 * i))) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [show 2 * (a + 1) + (d + 1) - 2 * i = (2 * a + (d + 2) - 2 * i) + 1 by omega,
        show 2 * (a + 1 + 1) + d - 2 * i = (2 * a + (d + 2) - 2 * i) + 2 by omega]
      linear_combination (F ^ i) * hrec (2 * a + (d + 2) - 2 * i)
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_range_succ (n := a + 1 + 1),
      Finset.sum_range_succ (fun i => F * (F ^ i * g (p ^ (2 * a + (d + 2) - 2 * i)))) (a + 1)]
    rw [show 2 * (a + 1 + 1) + d - 2 * (a + 1 + 1) = d by omega, show 2 * a + (d + 2) - 2 * (a + 1) = d by omega]
    ring
end GlobalTheory.EisM.HeckeRel
