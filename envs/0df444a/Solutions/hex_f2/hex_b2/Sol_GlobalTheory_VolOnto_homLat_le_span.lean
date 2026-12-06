-- Prove2me | solution 1 for GlobalTheory.VolOnto.homLat_le_span
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:37:10.069405+00:00
-- url     : https://prove2.me/submissions/9aeaa08b-d8dd-43ed-b9d0-200aad9c4eac

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixHomLatticeLeSpanIdealHomImage
import Theorems.hex_29.hex_ba.Thm_GlobalTheory_VolOnto_den_of_int
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_VolOnto_exists_frame
import Theorems.hex_e9.hex_97.Thm_GlobalTheory_VolOnto_exists_inv_of_notMem
import Theorems.hex_b0.hex_3c.Thm_GlobalTheory_VolOnto_mem_colSpan_iff
import Theorems.hex_9b.hex_40.Thm_GlobalTheory_VolOnto_uniform_den
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolOnto
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
variable {O E W Qq : Type} [CommRing O] [IsDedekindDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq]
theorem solution (P : HeightOneSpectrum O) {p : ℕ} (ρ : E →+* Qq) (hp : Irreducible (p : W))
    (h1 : ∀ x : O, ∃ y : W, ρ (algebraMap O E x) = algebraMap W Qq y ∧ (x ∈ P.asIdeal ↔ (p : W) ∣ y))
    {k k' : ℕ} (N : Submodule O (Fin k → E)) (N' : Submodule O (Fin k' → E)) (hN : N.FG)
    (a : Matrix (Fin k) (Fin k) Qq) (ha : IsUnit a.det)
    (hNa : Submodule.span W ((fun x i => ρ (x i)) '' (N : Set (Fin k → E))) = colSpan W a)
    (Y : Set (Matrix (Fin k') (Fin k) E))
    (hY : ∀ A : Matrix (Fin k') (Fin k) E, (∀ n ∈ N, A *ᵥ n ∈ N') →
      ∃ t : O, t ∉ P.asIdeal ∧ algebraMap O E t • A ∈ Y) :
    homLat W (colSpan W a) (Submodule.span W ((fun x i => ρ (x i)) '' (N' : Set (Fin k' → E)))) ≤
      Submodule.span W ((fun A : Matrix (Fin k') (Fin k) E => A.map ρ) '' Y) := by
  classical
  obtain ⟨B, T, hT, hB, hBa⟩ := exists_frame (W := W) ρ N a ha hNa
  have hdet : IsUnit (B.map ρ).det := by
    rw [hBa, Matrix.det_mul]
    refine ha.mul ?_
    have : (T.map (algebraMap W Qq)).det = algebraMap W Qq T.det := (RingHom.map_det _ _).symm
    rw [this]
    exact hT.map _
  have hBdet : IsUnit B.det := by
    have h2 : ρ B.det = (B.map ρ).det := RingHom.map_det ρ B
    rw [← h2] at hdet
    exact isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at hdet
  have hBB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hBdet
  have hBB' : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hBdet
  have hRB : (B⁻¹).map ρ * B.map ρ = 1 := by
    rw [← Matrix.map_mul, hBB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hBR : B.map ρ * (B⁻¹).map ρ = 1 := by
    rw [← Matrix.map_mul, hBB', Matrix.map_one _ (map_zero _) (map_one _)]
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv _ hT
  have hRa : (B⁻¹).map ρ * a = (T⁻¹).map (algebraMap W Qq) := by
    have h3 : a = B.map ρ * (T⁻¹).map (algebraMap W Qq) := by
      rw [hBa, Matrix.mul_assoc, ← Matrix.map_mul, hTT, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    rw [h3, ← Matrix.mul_assoc, hRB, Matrix.one_mul]
  have hint : ∀ n ∈ N, ∀ j, ∃ w : W, ρ ((B⁻¹ *ᵥ n) j) = algebraMap W Qq w := by
    intro n hn j
    have hm : (fun i => ρ (n i)) ∈ colSpan W a := hNa ▸ Submodule.subset_span ⟨n, hn, rfl⟩
    obtain ⟨c, hc⟩ := (mem_colSpan_iff a _).1 hm
    refine ⟨(T⁻¹ *ᵥ c) j, ?_⟩
    have e1 : ρ ((B⁻¹ *ᵥ n) j) = ((B⁻¹).map ρ *ᵥ (fun i => ρ (n i))) j := RingHom.map_mulVec ρ _ _ j
    have e2 : algebraMap W Qq ((T⁻¹ *ᵥ c) j) = ((T⁻¹).map (algebraMap W Qq) *ᵥ (fun i => algebraMap W Qq (c i))) j :=
      RingHom.map_mulVec _ _ _ j
    rw [e1, e2, hc, Matrix.mulVec_mulVec, hRa]
  intro x hx
  have hdec : x = ∑ j, vecMulVec (x *ᵥ (fun i => ρ (B i j))) ((B⁻¹).map ρ j) := by
    have h4 : x = (x * B.map ρ) * (B⁻¹).map ρ := by rw [Matrix.mul_assoc, hBR, Matrix.mul_one]
    conv_lhs => rw [h4]
    ext i l
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [hdec]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨s, hs, hden⟩ := uniform_den P N hN
    (((LinearMap.proj j : (Fin k → E) →ₗ[E] E) ∘ₗ (B⁻¹).mulVecLin).restrictScalars O) (fun n hn => by
      obtain ⟨w, hw⟩ := hint n hn j
      exact den_of_int P ρ h1 _ w hw)
  have hcol : x *ᵥ (fun i => ρ (B i j)) ∈
      Submodule.span W ((fun x i => ρ (x i)) '' (N' : Set (Fin k' → E))) :=
    hx _ (hNa ▸ Submodule.subset_span ⟨fun i => B i j, hB j, rfl⟩)
  suffices key : ∀ l ∈ Submodule.span W ((fun x i => ρ (x i)) '' (N' : Set (Fin k' → E))),
      vecMulVec l ((B⁻¹).map ρ j) ∈
        Submodule.span W ((fun A : Matrix (Fin k') (Fin k) E => A.map ρ) '' Y) from key _ hcol
  intro l hl
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨n', hn', rfl⟩ := hl
    let A : Matrix (Fin k') (Fin k) E := algebraMap O E s • vecMulVec n' (B⁻¹ j)
    have hA : ∀ n ∈ N, A *ᵥ n ∈ N' := by
      intro n hn
      obtain ⟨r, hr⟩ := hden n hn
      have e : A *ᵥ n = r • n' := by
        have hr' : algebraMap O E s * (B⁻¹ *ᵥ n) j = algebraMap O E r := hr
        ext i
        simp only [A, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Pi.smul_apply, smul_eq_mul,
          Algebra.smul_def]
        rw [← hr']
        simp [Matrix.mulVec, mul_comm, mul_assoc, mul_left_comm]
      rw [e]
      exact N'.smul_mem r hn'
    obtain ⟨t, ht, htY⟩ := hY A hA
    obtain ⟨u, hu⟩ := exists_inv_of_notMem P ρ hp h1
      (show t * s ∉ P.asIdeal from fun hm => (P.isPrime.mem_or_mem hm).elim ht hs)
    have e : vecMulVec (fun i => ρ (n' i)) ((B⁻¹).map ρ j) = u • (algebraMap O E t • A).map ρ := by
      ext i l
      simp only [A, Matrix.vecMulVec_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        Algebra.smul_def] at hu ⊢
      linear_combination (-(ρ (n' i) * ρ (B⁻¹ j l))) * hu
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, htY, rfl⟩)
  | zero =>
    have : vecMulVec (0 : Fin k' → Qq) ((B⁻¹).map ρ j) = 0 := by ext i l; simp [Matrix.vecMulVec_apply]
    rw [this]; exact Submodule.zero_mem _
  | add l l' _ _ hl hl' =>
    have : vecMulVec (l + l') ((B⁻¹).map ρ j) = vecMulVec l ((B⁻¹).map ρ j) + vecMulVec l' ((B⁻¹).map ρ j) := by
      ext i m; simp [Matrix.vecMulVec_apply, add_mul]
    rw [this]; exact Submodule.add_mem _ hl hl'
  | smul w l _ hl =>
    have : vecMulVec (w • l) ((B⁻¹).map ρ j) = w • vecMulVec l ((B⁻¹).map ρ j) := by
      ext i m; simp [Matrix.vecMulVec_apply, Algebra.smul_def, mul_assoc]
    rw [this]; exact Submodule.smul_mem _ _ hl
