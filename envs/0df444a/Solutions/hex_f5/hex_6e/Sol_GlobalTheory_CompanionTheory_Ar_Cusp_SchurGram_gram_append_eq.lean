-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram.gram_append_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:09:05.383836+00:00
-- url     : https://prove2.me/submissions/3f156147-e922-4f34-903e-00e6f9ff3b4e

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_1b.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrame
import Theorems.hex_4d.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_smul_left
import Theorems.hex_ce.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_sum_left
import Theorems.hex_cb.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_gram_append_det
import Theorems.hex_f1.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_exists_eigLin
import Theorems.hex_dd.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_eigComp_mem
import Theorems.hex_8f.hex_87.Thm_GlobalTheory_CompanionTheory_Relay_isotropic_eigencomponent_conjugate_form
import Theorems.hex_ea.hex_dd.Thm_GlobalTheory_CompanionTheory_Relay_riemann_lattice_eigen_projection
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_58.hex_57.Thm_GlobalTheory_T_isotropic_eigencomponent_conjugate_form
import Theorems.hex_9b.hex_07.Thm_GlobalTheory_T_riemann_lattice_eigen_projection
import Theorems.hex_6c.hex_20.Thm_LevelTowerAlt_ip_sum_left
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.Regular
namespace GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g g' : ℕ) (Λ Λ' : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] [AddCommGroup Λ'] [Module (𝓞 E) Λ'] (R : RiemLat E g Λ) (R' : RiemLat E g' Λ') (q : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (I : Submodule (𝓞 E) Λ) (s : 𝓞 E →+* ℂ) (r k : ℕ) (v : Fin r → Λ) (x : Fin k → Fin g → ℂ), IsIsoSub R.form I → IsNzFamily I r v → LinearMap.ker q = Submodule.span ℂ (R.P '' I) → (∀ y z, (∀ u ∈ I, R.ip (R.P u) y = 0) → R'.ip (q y) (q z) = R.ip y z) → (∀ j, x j ∈ eigSp R.B s) → (R.gram (Fin.append (fun a => eigComp R.B s (R.P (v a))) x)).det = (R.gram (fun a => eigComp R.B s (R.P (v a)))).det * (R'.gram (fun j => q (x j))).det := by
  intro E _ _ _ g g' Λ Λ' _ _ _ _ R R' q I s r k v x hI hv hq hR hx
  classical
  obtain ⟨-, hvI, hvli, hidx⟩ := hv
  obtain ⟨-, -, h1, h2, h3⟩ := GlobalTheory.T.riemann_lattice_eigen_projection E g Λ Unit R
  have hwli : LinearIndependent ℂ fun a => eigComp R.B s (R.P (v a)) :=
    (GlobalTheory.T.isotropic_eigencomponent_conjugate_form E g Λ Unit R I hI s).2 r v hvI hvli
  obtain ⟨M, hz, hdet⟩ := gram_append_det R _ x hwli
  rw [hdet]
  congr 2
  obtain ⟨Ls, hLs⟩ := exists_eigLin R s
  set w : Fin r → Fin g → ℂ := fun a => eigComp R.B s (R.P (v a)) with hw
  set z : Fin k → Fin g → ℂ := fun j => x j - ∑ a, M a j • w a with hzdef
  have hstable : ∀ a, ∀ y ∈ Submodule.span ℂ (R.P '' I), R.B a y ∈ Submodule.span ℂ (R.P '' I) := by
    intro a y hy
    have hle : (Submodule.span ℂ (R.P '' I)).map (R.B a) ≤ Submodule.span ℂ (R.P '' I) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a • u, I.smul_mem a hu, R.act a u⟩
    exact hle (Submodule.mem_map_of_mem hy)
  have hwq : ∀ a, q (w a) = 0 := fun a => by
    have : w a ∈ LinearMap.ker q := by
      rw [hq]
      exact eigComp_mem R _ hstable s (Submodule.subset_span ⟨v a, hvI a, rfl⟩)
    exact this
  have hqz : ∀ j, q (z j) = q (x j) := fun j => by
    simp [hzdef, map_sub, map_sum, hwq]
  have hzeig : ∀ j, z j ∈ eigSp R.B s := fun j =>
    Submodule.sub_mem _ (hx j) (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ((h1 s).1 _))
  have hspan : ∀ u ∈ I, ∀ j, R.ip (eigComp R.B s (R.P u)) (z j) = 0 := by
    intro u hu j
    obtain ⟨n, hn, -, hmem⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero hidx (a := u) hu
    have hmem' : n • u ∈ Submodule.span (𝓞 E) (Set.range v) := hmem.1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 E)).1 hmem'
    have e1 : (n : ℂ) • eigComp R.B s (R.P u) = ∑ a, s (c a) • w a := by
      have e2 := (h1 s).2.2.2 (n : 𝓞 E) (R.P u)
      rw [← R.act, Nat.cast_smul_eq_nsmul, ← hc, map_natCast] at e2
      rw [← e2, map_sum, ← hLs, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [R.act, hLs, (h1 s).2.2.2, hw]
    have e3 : starRingEnd ℂ (n : ℂ) * R.ip (eigComp R.B s (R.P u)) (z j) = 0 := by
      rw [← ip_smul_left, e1, ip_sum_left]
      simp only [ip_smul_left]
      exact Finset.sum_eq_zero fun a _ => by rw [hz a j, mul_zero]
    refine (mul_eq_zero.1 e3).resolve_left ?_
    simpa using hn.ne'
  have horth : ∀ j, ∀ u ∈ I, R.ip (R.P u) (z j) = 0 := by
    intro j u hu
    rw [← h2 (R.P u), ip_sum_left]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t.comp (algebraMap (𝓞 E) E) = s
    · rw [ht]
      exact hspan u hu j
    · exact h3 _ s ht _ ((h1 _).1 _) _ (hzeig j)
  ext i j
  simp only [RiemLat.gram, Matrix.of_apply]
  rw [← hqz i, ← hqz j]
  exact (hR _ _ (horth i)).symm
end GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
