-- Prove2me | solution 1 for GlobalTheory.Chain.StepVac.placeModel_span_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:06:11.882849+00:00
-- url     : https://prove2.me/submissions/c79a4a89-bfb2-407e-8d5b-e217a3170bb1

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivariantOfWave
import Theorems.hex_e9.hex_5f.Thm_GlobalTheory_Chain_StepVac_ne_zero_of_wave
import Theorems.hex_0e.hex_7e.Thm_GlobalTheory_Chain_StepVac_placeModel_wave
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_69.hex_ea.Thm_GlobalTheory_LatFinMod_latO_finite_mod
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_LatVac_latO_selfDual_approx_sign
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_PlaceDatum_infPart_cA
import Theorems.hex_04.hex_d2.Thm_GlobalTheory_PlaceDatum_infPart_of_half
import Theorems.hex_6b.hex_50.Thm_GlobalTheory_PlaceDatum_mem_waveSpan
import Theorems.hex_8f.hex_72.Thm_GlobalTheory_PlaceModel_halfInd_eq_ind
import Theorems.hex_a5.hex_ca.Thm_GlobalTheory_PlaceModel_half_div
import Theorems.hex_be.hex_d8.Thm_GlobalTheory_PlaceModel_heisL_comm
import Theorems.hex_64.hex_0b.Thm_GlobalTheory_PlaceModel_heisL_half
import Theorems.hex_95.hex_41.Thm_GlobalTheory_PlaceModel_heisL_heisL
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_PlaceModel_inv_smul_nsmul
import Theorems.hex_35.hex_2d.Thm_GlobalTheory_PlaceModel_isBichar_symplO
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_07.hex_22.Thm_P2M_GlobalTheory_PlaceDatum_exists_nsmul_mem_latO__f2ae63e8ec48


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.StepVac
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum
variable {D : D7} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.Chain.StepVac
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S ΛS)
    (hT : IsSelfDualC T ΛT) {e : AE D} (he : e * e = e) (hec : e * cA D e = 0) (hinf : infPart D e = 0)
    {f₀ Φ : WO S T → ℂ} {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
    (hTm : IsPlaceModel ψ (symplO S T) (heisO ψ S T) e (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm)
    (hΦ : IsSBHalf e (latO S T ΛS ΛT fun _ => True) Φ) :
    Tm Φ ∈ Submodule.span ℂ (Set.range fun a : {a : WO S T // a.map (infPart D) = 0} => heisO ψ S T a f₀) ∧
      (f₀ ≠ 0 → Φ ≠ 0 → Tm Φ ≠ 0) := by
  have hdual := (GlobalTheory.LatVac.latO_selfDual_approx_sign D ψ S T _ _ hψ hS hT).1
  have hfin0 := GlobalTheory.LatFinMod.latO_finite_mod D S T _ _ hS.1.fg hT.1.fg fun _ => True
  have hden0 := fun t ht => exists_nsmul_mem_latO' hS.1 hT.1 t ht
  have he' : cA D e * cA D e = cA D e := by rw [← RingHom.map_mul, he]
  have hsm : ∀ a : AE D, a * a = a → ∀ u ∈ latO S T ΛS ΛT fun _ => True,
      a • u ∈ (latO S T ΛS ΛT fun _ => True) ⊓ half S T a := fun a ha u hu =>
    AddSubgroup.mem_inf.2 ⟨GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ a
      (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← RingHom.map_mul, ha])) u hu, by rw [mem_half, smul_smul, ha]⟩
  generalize (latO S T ΛS ΛT fun _ => True) = Λ at *
  have fX : ∀ x ∈ half S T e, x.map (infPart D) = 0 := fun x hx => infPart_of_half hinf ((isHalf_iff S T).2 hx)
  have fY : ∀ x ∈ half S T (cA D e), x.map (infPart D) = 0 := fun x hx =>
    infPart_of_half (infPart_cA hinf) ((isHalf_iff S T).2 hx)
  have hLL' : ∀ u ∈ Λ ⊓ half S T e, ∀ y ∈ Λ ⊓ half S T (cA D e), ψ (symplO S T u y) = 1 := fun u hu y hy =>
    (hdual u (fX u hu.2)).1 hu.1 y hy.1
  have hX : ∀ x ∈ half S T e, (∀ y ∈ Λ ⊓ half S T (cA D e), ψ (symplO S T x y) = 1) → x ∈ Λ ⊓ half S T e :=
    fun x hx h => by
      refine ⟨(hdual x (fX x hx)).2 fun u hu => ?_, hx⟩
      have := h _ (hsm _ he' u hu)
      rwa [← symplO_smul, (mem_half S T).1 hx] at this
  have hfin : ∀ k : ℕ, 0 < k → ∃ R : Set (WO S T), R.Finite ∧
      ∀ t ∈ Λ ⊓ half S T e, ∃ r ∈ R, ∃ u ∈ Λ ⊓ half S T e, t = r + k • u := fun k hk => by
    obtain ⟨R, hR, h⟩ := hfin0 k hk
    refine ⟨(fun r => e • r) '' R, hR.image _, fun t ht => ?_⟩
    obtain ⟨r, hr, u, hu, htr⟩ := h t ht.1
    refine ⟨_, ⟨r, hr, rfl⟩, e • u, hsm e he u hu, ?_⟩
    have := (mem_half S T).1 ht.2
    rw [← this, htr, smul_add, smul_comm e k u]
  have tf : ∀ k : ℕ, 0 < k → Function.Injective fun t : WO S T => k • t := fun k hk a b hab => by
    rw [← inv_smul_nsmul S T hk a, ← inv_smul_nsmul S T hk b]
    exact congrArg _ hab
  have hb := isBichar_symplO S T ψ
  have hw := placeModel_wave ψ Λ hLL' (fun y hy => hden0 y (fY y hy)) hTm
  obtain ⟨h1, k, hk, h2, h3⟩ := hΦ
  have h1' : ∀ t, Φ t ≠ 0 → t ∈ half S T e := fun t ht => (isHalf_iff S T).1 (h1 t ht)
  have h2' : ∀ u ∈ Λ ⊓ half S T e, ∀ t, Φ (t + k • u) = Φ t := fun u hu => h2 u hu.1 ((isHalf_iff S T).2 hu.2)
  have h3' : ∀ t, Φ t ≠ 0 → k • t ∈ Λ ⊓ half S T e := fun t ht => ⟨h3 t ht, (half S T e).nsmul_mem (h1' t ht) _⟩
  have hm : Φ ∈ waveSpan (fun x y : WO S T => ψ (symplO S T x y)) (half S T e) (half S T (cA D e)) (Λ ⊓ half S T e) :=
    mem_waveSpan hb inf_le_right inf_le_right hLL' hX (half_div S T e) (half_div S T _) tf hfin Φ h1' k hk h2' h3'
  refine ⟨?_, fun hf hΦ0 => ?_⟩
  · refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ hm)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hw x hx y hy, heisL_heisL]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x + y, ?_⟩, rfl⟩)
    ext i j
    change infPart D (x i j + y i j) = 0
    rw [RingHom.map_add, show infPart D (x i j) = 0 from congrFun (congrFun (fX x hx) i) j,
      show infPart D (y i j) = 0 from congrFun (congrFun (fY y hy) i) j, add_zero]
  · have c1 : cA D e * e = 0 := by rw [mul_comm, hec]
    have c2 : cA D (cA D e) * cA D e = 0 := by rw [cA_cA, hec]
    have v1 := hTm.vac
    rw [one_smul, halfInd_eq_ind] at v1
    exact ne_zero_of_wave hb inf_le_right inf_le_right hLL' hX (half_div S T e) (half_div S T _) tf hfin
      (heisL S T ψ) (heisL_half S T ψ c1) (heisL_half S T ψ c2) (fun x _ y _ => heisL_comm S T ψ x y) f₀ Tm hw v1 hf
      Φ hΦ0 h1' k hk h2' h3'
end GlobalTheory.Chain.StepVac
