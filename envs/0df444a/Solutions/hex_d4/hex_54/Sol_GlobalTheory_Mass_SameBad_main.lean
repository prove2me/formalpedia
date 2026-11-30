-- Prove2me | solution 1 for GlobalTheory.Mass.SameBad.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:47:23.465272+00:00
-- url     : https://prove2.me/submissions/55fa3e16-6aed-4c42-b1c0-8148239ef095

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_ed.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExtensionTotallyDefiniteHermitianStatement
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMaximalIntegralHermitianLatticeOrthonormalStatement
import Definitions.hex_8f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MaximalHermitianLatticeBadPrimesIffGramDetStatement
import Definitions.hex_b1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemHcompl
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_70.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteHermitianIsometricOfSameBadPrimes
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_Mass_SameBad_normUnit_mul
import Theorems.hex_2f.hex_2e.Thm_GlobalTheory_Mass_SameBad_nondeg_of_PD
import Theorems.hex_6a.hex_ac.Thm_GlobalTheory_Mass_SameBad_ext_symm
import Theorems.hex_9d.hex_0e.Thm_GlobalTheory_Mass_SameBad_ext_PD
import Theorems.hex_f9.hex_a7.Thm_GlobalTheory_Mass_SameBad_exists_basis
import Theorems.hex_ab.hex_b1.Thm_GlobalTheory_Mass_SameBad_exists_unimodular
import Theorems.hex_78.hex_d4.Thm_GlobalTheory_Mass_SameBad_iso_of_ortho
import Theorems.hex_55.hex_01.Thm_GlobalTheory_Mass_SameBad_cancel
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_05.hex_81.Thm_GlobalTheory_Mass_LocWitt_Rel_trans
import Theorems.hex_d7.hex_2e.Thm_GlobalTheory_T_maximalHermitianLattice_badPrimes_iff_gramDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.SameBad
namespace GlobalTheory.Mass.SameBad
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → PD h → (∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (k : W →ₗ⋆[K] W →ₗ[K] K), k.IsSymm → PD k → (∃ L : Submodule (𝓞 K) W, Submodule.IsLattice K L ∧ IsUnimodular k L) → ∃ I : Submodule (𝓞 K) W, IsOrthoLattice k I (Module.finrank K W)) → ∀ (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V'] (h' : V' →ₗ⋆[K] V' →ₗ[K] K), h'.IsSymm → PD h' → Module.finrank K V = Module.finrank K V' → ∀ (M : Submodule (𝓞 K) V) (M' : Submodule (𝓞 K) V'), IsMaxLat h M → IsMaxLat h' M' → badP h M = badP h' M' → ∃ e : V ≃ₗ[K] V', ∀ x y, h' (e x) (e y) = h x y := by
  intro K V _ _ _ _ _ _ _ _ h hK hs hp lan V' _ _ _ _ _ h' hs' hp' hd M M' hM hM' hbad
  obtain ⟨b, d1, d2⟩ := exists_basis hK hs hp
  obtain ⟨b', -, d2'⟩ := exists_basis hK hs' hp'
  obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have p1 := fun P => GlobalTheory.T.maximalHermitianLattice_badPrimes_iff_gramDet K V h hK hs (nondeg_of_PD h hp) M hM _ b P
  have p2 := fun P => GlobalTheory.T.maximalHermitianLattice_badPrimes_iff_gramDet K V' h' hK hs' (nondeg_of_PD h' hp') M' hM' _ b' P
  generalize hβ : (Matrix.of fun i l => h (b i) (b l)).det = β at d1 d2 p1
  generalize hβ' : (Matrix.of fun i l => h' (b' i) (b' l)).det = β' at d2' p2
  have β0 : β ≠ 0 := by
    intro h0
    simpa [h0] using d2 τ
  have β0' : β' ≠ 0 := by
    intro h0
    simpa [h0] using d2' τ
  have s1 := ext_symm hs d1
  have s2 := ext_symm hs' d1
  have q1 := ext_PD hK hp d2
  have q2 := ext_PD hK hp' d2
  obtain ⟨I, hI⟩ := lan _ _ s1 q1 (exists_unimodular hK s1 q1 b fun P hP hc => by
    rw [hβ]; exact normUnit_mul hP hc β0 β0 Iff.rfl)
  obtain ⟨J, hJ⟩ := lan _ _ s2 q2 (exists_unimodular hK s2 q2 b' fun P hP hc => by
    rw [hβ']
    refine normUnit_mul hP hc β0' β0 (not_iff_not.1 ?_)
    have a1 := p1 P hP
    have a2 := p2 P hP
    rw [hbad] at a1
    simp only [hc, true_and] at a1 a2
    exact a2.symm.trans a1)
  rw [Module.finrank_prod] at hI hJ
  rw [← hd] at hJ
  obtain ⟨φ, hφ⟩ := iso_of_ortho hI hJ
  exact cancel hK hp β0 s2 q2 hd φ hφ
end GlobalTheory.Mass.SameBad
