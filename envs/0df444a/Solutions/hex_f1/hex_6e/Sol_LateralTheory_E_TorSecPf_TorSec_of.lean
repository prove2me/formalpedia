-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.TorSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:15:50.683763+00:00
-- url     : https://prove2.me/submissions/896b950b-147c-4391-bd55-937b6ec9cd83

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
import Theorems.hex_b3.hex_31.Thm_LateralTheory_E_TorSecPf_mem_tor
import Theorems.hex_43.hex_27.Thm_LateralTheory_E_TorSecPf_rL_alg
import Theorems.hex_58.hex_cb.Thm_LateralTheory_E_TorSecPf_rR_alg
import Theorems.hex_23.hex_53.Thm_LateralTheory_E_TorSecPf_lcOf_spec
import Theorems.hex_c6.hex_4d.Thm_LateralTheory_E_TorSecPf_eps_mul_sum
import Theorems.hex_2c.hex_04.Thm_LateralTheory_E_TorSecPf_sheetF
import Theorems.hex_f9.hex_83.Thm_LateralTheory_E_TorSecPf_sheetG
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
namespace LateralTheory.E.TorSecPf
theorem _root_.solution : TorSec := by
  rintro q _ S _ f g _hfg φ ε hε hφ
  letI := (torMap f g hε).toAlgebra
  rintro ⟨s⟩
  have hs : ∀ a, s.toRingHom (torMap f g hε a) = a := fun a => s.commutes a
  obtain ⟨N, t, δ, hδ, ht, hσ⟩ := sheetF hε s.toRingHom hs
  obtain ⟨δ', hδ', hev⟩ := sheetG hε s.toRingHom hs
  refine ⟨-lcOf hδ, -lcOf hδ', ?_⟩
  ext P
  show φ P = -(lcOf hδ (PrimeSpectrum.comap (rL f g) P)) - -(lcOf hδ' (PrimeSpectrum.comap (rR f g) P))
  have hk0 : rL f g (δ (lcOf hδ (PrimeSpectrum.comap (rL f g) P))) ∉ P.asIdeal := fun h =>
    lcOf_spec hδ (PrimeSpectrum.comap (rL f g) P) (by rw [PrimeSpectrum.comap_asIdeal]; exact h)
  have hm0 : rR f g (δ' (lcOf hδ' (PrimeSpectrum.comap (rR f g) P))) ∉ P.asIdeal := fun h =>
    lcOf_spec hδ' (PrimeSpectrum.comap (rR f g) P) (by rw [PrimeSpectrum.comap_asIdeal]; exact h)
  generalize lcOf hδ (PrimeSpectrum.comap (rL f g) P) = k0 at hk0 ⊢
  generalize lcOf hδ' (PrimeSpectrum.comap (rR f g) P) = m0 at hm0 ⊢
  have hc0 : ε (φ P) ∉ P.asIdeal := (hφ P (φ P)).1 rfl
  suffices h : k0 = m0 - φ P by rw [h]; ring
  by_contra hne
  have htor := (mem_tor hε _).1 (t k0).2 (m0 - φ P)
  rw [ht k0, Pi.single_apply, if_neg (Ne.symm hne), map_zero] at htor
  have h1 : ε (φ P) * rR f g ((t k0 : Amb f g q).2 m0) = 0 := by
    have := congrArg (ε (φ P) * ·) htor
    simp only [mul_zero] at this
    rw [eps_mul_sum hε, sub_add_cancel] at this
    exact this.symm
  have h2 : rR f g ((t k0 : Amb f g q).2 m0) ∈ P.asIdeal :=
    (P.isPrime.mem_or_mem (by rw [h1]; exact P.asIdeal.zero_mem)).resolve_left hc0
  have h3 : rR f g (algebraMap S _ (s.toRingHom (t k0))) ∈ P.asIdeal := by
    have : rR f g (algebraMap S _ (s.toRingHom (t k0))) * rR f g (δ' m0) ∈ P.asIdeal := by
      rw [← map_mul, hev, map_mul]; exact P.asIdeal.mul_mem_right _ h2
    exact (P.isPrime.mem_or_mem this).resolve_right hm0
  have h4 : rL f g (algebraMap S _ (s.toRingHom (t k0))) ∈ P.asIdeal := by
    rw [rL_alg]; rwa [rR_alg] at h3
  rw [hσ k0, map_mul, map_pow, rL_alg] at h4
  have hu : IsUnit (algebraMap S (Localization.Away (f * g)) f) :=
    isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (f * g))
  rcases P.isPrime.mem_or_mem h4 with h | h
  · exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (hu.pow N))
  · exact hk0 h
end LateralTheory.E.TorSecPf
