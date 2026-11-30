-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.theta_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:23:49.280454+00:00
-- url     : https://prove2.me/submissions/a6ff2a53-2e5c-4a25-ba48-218e3a813a0e

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_d2.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_theta_apply
import Theorems.hex_0e.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_emb_apply
import Theorems.hex_2f.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_psi_injective
import Theorems.hex_2f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_exists_psi
import Theorems.hex_7b.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_psi_single
import Theorems.hex_e9.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_sum_dual_mul
import Theorems.hex_aa.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_exists_linearMap_of_independent
import Theorems.hex_bd.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_EigLat_sum_dual_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
variable [Fintype (E →+* L)]
variable [CharZero L]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
theorem _root_.solution (hcard : Fintype.card (E →+* L) = Module.finrank ℚ E)
    (ρ : 𝓞 E →+* Module.End L V) {I : AddSubgroup V} {r : ℕ} {v : Fin r → V} (hv : IsOFamily ρ I v)
    (hst : ∀ a, ∀ x ∈ I, ρ a x ∈ I)
    (hI : ∃ (n : ℕ) (e : Fin n → V), LinearIndependent L e ∧ AddSubgroup.closure (Set.range e) = I) :
    Function.Injective (theta ρ v) := by
  classical
  obtain ⟨n, e, hli, hcl⟩ := hI
  have hinj := psi_injective hcard ρ v hv.2.1
  have he : ∀ j, e j ∈ I := fun j => hcl ▸ AddSubgroup.subset_closure ⟨j, rfl⟩
  choose x hx using fun j => exists_psi hcard ρ hv (he j)
  obtain ⟨G, hG⟩ := exists_linearMap_of_independent hli (fun j => (emb (x j) : (E →+* L) → Fin r → L))
  have hGI : ∀ y ∈ I, ∀ x', psi ρ v x' = y → G y = emb x' := by
    intro y hy
    rw [← hcl] at hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      intro x' h
      rw [hinj (h.trans (hx j).symm), hG]
    | zero =>
      intro x' h
      rw [hinj (h.trans (map_zero _).symm)]
      simp
    | add y z hy hz ihy ihz =>
      intro x' h
      obtain ⟨xy, hxy⟩ := exists_psi hcard ρ hv (hcl ▸ hy)
      obtain ⟨xz, hxz⟩ := exists_psi hcard ρ hv (hcl ▸ hz)
      have : x' = xy + xz := hinj (by rw [h, map_add, hxy, hxz])
      rw [map_add, ihy xy hxy, ihz xz hxz, this, map_add]
    | neg y hy ih =>
      intro x' h
      obtain ⟨xy, hxy⟩ := exists_psi hcard ρ hv (hcl ▸ hy)
      have : x' = -xy := hinj (by rw [h, map_neg, hxy])
      rw [map_neg, ih xy hxy, this, map_neg]
  have hGP : ∀ (t : E →+* L) (a : Fin r),
      G (HT.eigProj ρ t (v a)) = Pi.single t (Pi.single a 1) := by
    intro t a
    have h1 : ∀ k, G (ρ (RingOfIntegers.basis E k) (v a)) =
        emb ((RingOfIntegers.basis E k : 𝓞 E) • (Pi.single a 1 : Fin r → E)) := by
      intro k
      refine hGI _ (hst _ _ (hv.1 a)) _ ?_
      rw [psi_smul, psi_single hcard]
    simp only [HT.eigProj, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h1]
    funext u b
    simp only [Finset.sum_apply, Pi.smul_apply, emb_apply, smul_eq_mul]
    by_cases hb : b = a
    · subst hb
      simp only [Pi.single_eq_same, Algebra.smul_def, mul_one]
      have := sum_dual_mul t u
      by_cases htu : u = t
      · subst htu
        simpa using this
      · rw [if_neg (Ne.symm htu)] at this
        rw [Pi.single_eq_of_ne htu]
        simpa using this
    · have h0 : (Pi.single a 1 : Fin r → E) b = 0 := Pi.single_eq_of_ne hb 1
      simp only [h0, smul_zero, map_zero, mul_zero, Finset.sum_const_zero]
      by_cases htu : u = t
      · subst htu
        simp [Pi.single_eq_of_ne hb]
      · simp [Pi.single_eq_of_ne htu]
  have hleft : Function.LeftInverse G (theta ρ v) := by
    intro z
    simp only [theta_apply, map_sum, map_smul, hGP]
    funext u b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single u, Finset.sum_eq_single b]
    · simp
    · intro a _ hab
      simp [Pi.single_eq_of_ne hab.symm]
    · simp
    · intro t _ htu
      simp [Pi.single_eq_of_ne htu.symm]
    · simp
  exact hleft.injective
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
