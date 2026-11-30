-- Prove2me | solution 1 for GlobalTheory.DegVol.RealMat.real_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:04:20.089338+00:00
-- url     : https://prove2.me/submissions/256b224e-49be-46f9-afd6-055e0a9806d7

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Theorems.hex_04.hex_ef.Thm_GlobalTheory_DegVol_RealMat_phi_inj
import Theorems.hex_58.hex_a5.Thm_GlobalTheory_DegVol_RealMat_mat_unique
import Theorems.hex_de.hex_c0.Thm_GlobalTheory_DegVol_RealMat_mat_exists
import Theorems.hex_70.hex_0f.Thm_GlobalTheory_DegVol_RealMat_isReal_mul
import Theorems.hex_69.hex_59.Thm_GlobalTheory_DegVol_RealMat_nset_of_inN
import Theorems.hex_26.hex_2c.Thm_GlobalTheory_DegVol_RealMat_inN_of_nset
import Theorems.hex_8e.hex_03.Thm_GlobalTheory_DegVol_RealMat_isUnit_det
import Theorems.hex_8a.hex_f6.Thm_GlobalTheory_DegVol_RealMat_vInv_pos
import Theorems.hex_18.hex_fd.Thm_GlobalTheory_UnipStab_common_unipotent_stabiliser


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RealMat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {k r : ℕ} {σ : K →+* ℂ} {Φ : V → Fin (2 * r + k + 1) → ℂ}
namespace GlobalTheory.DegVol.RealMat
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ), ∀ (N : NF H r) (k : ℕ) (ι : Type) [Fintype ι] (σ : ι → (K →+* ℂ)) (β : Fin r → ℕ) (Φ : ι → V → Fin (2 * r + k + 1) → ℂ) (z z' : ι → Fin (2 * r + k + 1) → ℂ) (g : ι → Mat k r), IsPlaces σ → Module.finrank K V = 2 * r + k + 1 → (∀ v, IsFrameOf N k (σ v) (2 * Formalism.HermitianLatticesTheory.vInv K) β (Φ v) (z v) (z' v) (g v)) → (∀ s : V ≃ₗ[K] V, ∃! m : ι → Mt k r, ∀ v x, Matrix.of (m v) *ᵥ Φ v x = Φ v (s x)) ∧ (∀ s t : V ≃ₗ[K] V, Nonempty ι → (∀ v x, Φ v (s x) = Φ v (t x)) → s = t) ∧ realPts Φ (N.R : Set (V ≃ₗ[K] V)) ⊆ RP k r g ∧ ∀ (s : V ≃ₗ[K] V) (m : ι → Mt k r), (∀ v x, Matrix.of (m v) *ᵥ Φ v x = Φ v (s x)) → Nonempty ι → m ∈ RP k r g → s ∈ N.R := by
  intro K V _ _ _ _ _ _ _ _ H hK r N k ι _ σ β Φ z z' g _ hd hF
  have hR : ∀ s : V ≃ₗ[K] V, s ∈ N.R ↔ N.F.InN (s : V →ₗ[K] V) ∧ N.F'.InN (s : V →ₗ[K] V) :=
    (GlobalTheory.UnipStab.common_unipotent_stabiliser K V H hK r N).1
  have hr : ∀ v, IsReal H k r (σ v) (Φ v) := fun v => (hF v).1
  have hg : ∀ v, g v ∈ UH (Hpk k r) := fun v => (hF v).2.2.2.2.1.choose_spec.1
  have hu : ∀ v, IsUnit (g v).det := fun v => isUnit_det (hg v)
  have hr' : ∀ v, IsReal H k r (σ v) fun x => g v *ᵥ Φ v x := fun v => isReal_mul (hr v) (hg v) (hu v)
  have ht : ∀ a : Fin r, ((((2 * Formalism.HermitianLatticesTheory.vInv K) ^ (r - a.val) : ℝ)) : ℂ) ≠ 0 := fun a => by
    have := vInv_pos K
    exact_mod_cast (by positivity : (2 * Formalism.HermitianLatticesTheory.vInv K) ^ (r - a.val) ≠ 0)
  have hconj : ∀ (v) (s : V ≃ₗ[K] V) (m : Mat k r), (∀ x, m *ᵥ Φ v x = Φ v (s x)) →
      ∀ x, (g v * m * (g v)⁻¹) *ᵥ (g v *ᵥ Φ v x) = g v *ᵥ Φ v (s x) := fun v s m hm x => by
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (hu v), Matrix.mul_one, ← mulVec_mulVec, hm]
  refine ⟨fun s => ?_, fun s t ⟨v⟩ e => LinearEquiv.ext fun x => phi_inj (hr v) (e v x), ?_, fun s m hm ⟨v⟩ hP => ?_⟩
  · choose m hm using fun v => mat_exists (hr v) hd (s : V →ₗ[K] V)
    refine ⟨fun v => Matrix.of.symm (m v), fun v x => hm v x, fun m' hm' => funext fun v => ?_⟩
    exact mat_unique (hr v) (m := Matrix.of (m' v)) (m' := m v) fun x => (hm' v x).trans (hm v x).symm
  · rintro m ⟨s, hs, hm⟩ v
    obtain ⟨h1, h2⟩ := (hR s).1 hs
    exact ⟨nset_of_inN (hr v) ht (fun a => ((hF v).2.2.2.2.2.1 a).1) (hm v) h1,
      nset_of_inN (hr' v) ht (fun a => ((hF v).2.2.2.2.2.1 a).2) (hconj v s _ (hm v)) h2⟩
  · exact (hR s).2 ⟨inN_of_nset (hr v) ht (fun a => ((hF v).2.2.2.2.2.1 a).1) (hm v) (hP v).1,
      inN_of_nset (hr' v) ht (fun a => ((hF v).2.2.2.2.2.1 a).2) (hconj v s _ (hm v)) (hP v).2⟩
end GlobalTheory.DegVol.RealMat
