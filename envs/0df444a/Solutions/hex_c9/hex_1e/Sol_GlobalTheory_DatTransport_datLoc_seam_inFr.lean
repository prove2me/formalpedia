-- Prove2me | solution 1 for GlobalTheory.DatTransport.datLoc_seam_inFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:52:14.445825+00:00
-- url     : https://prove2.me/submissions/b0cc8c7f-2fe3-479f-a8c2-429249759a21

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
import Theorems.hex_06.hex_9e.Thm_GlobalTheory_DatTransport_perO_apply_mem
import Theorems.hex_70.hex_87.Thm_GlobalTheory_DatTransport_aaOf_le_locP_seamP
import Theorems.hex_c0.hex_82.Thm_GlobalTheory_DatTransport_mem_homAt_iff
import Theorems.hex_e3.hex_8c.Thm_GlobalTheory_DatTransport_seamHom_inFr_sub
import Theorems.hex_62.hex_8c.Thm_GlobalTheory_DatTransport_seamHom_inFr_natCast_smul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
namespace GlobalTheory.DatTransport
theorem _root_.solution : ∀ {D : D7} {X : Fields} (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (S : Finset (HeightOneSpectrum (𝓞 X.E))) {a b : ℕ} (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (f : (Fin a → D.host.E) ≃ₗ[D.host.E] (Fin a → D.host.E)) (f' : (Fin b → D.host.E) ≃ₗ[D.host.E] (Fin b → D.host.E)) (cA cB : ℕ), 0 < cA → 0 < cB → ∀ (Ξ : HomE X.E a b → X.K), (∀ P ∈ S, Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Submodule.span (𝓞 X.E) {r | ∃ c ∈ cc, ∃ t ∈ D.host.AA0, r = s.iE.symm ((((c : 𝓞 D.host.K) : D.host.K) : D.host.E) * t)}) = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (1 : Submodule (𝓞 X.E) X.E)) → (∀ x, Ξ x ≠ 0 → x ∈ divLat cA (homAt S N N')) → (∀ x, ∀ y ∈ mulLat cB (homAt S N N'), Ξ (x + y) = Ξ x) → DatLoc D cc (S.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding) (cA * cB) ((s.lat N).map (f.toLinearMap.restrictScalars (𝓞 D.host.E))) ((s.lat N').map (f'.toLinearMap.restrictScalars (𝓞 D.host.E))) (fun z => s.σ₀ (Ξ (seamHom s (inFr f f' z)))) ∧ ∀ z, s.σ₀ (Ξ (seamHom s (inFr f f' z))) ≠ 0 → z ∈ divLat (cA * cB) (homAt (S.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding) ((s.lat N).map (f.toLinearMap.restrictScalars (𝓞 D.host.E))) ((s.lat N').map (f'.toLinearMap.restrictScalars (𝓞 D.host.E)))) := by
  intro D X s cc S a b N N' f f' cA cB hA hB Ξ hAA hsupp hinv
  have hH := mem_homAt_iff s S N N' f f'
  constructor
  · intro x x' hx
    have hAA' : ∀ P ∈ S.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding,
        Formalism.L2.PairingIndexBounds.F.aaOf D cc ≤ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (1 : Submodule (𝓞 D.host.E) D.host.E) := by
      intro P hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.1 hP
      exact aaOf_le_locP_seamP s cc Q (hAA Q hQ)
    set d := (((cA * cB : ℕ) : D.host.E))⁻¹ • (x - x') with hd
    have hdH : d ∈ homAt (S.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding)
        ((s.lat N).map (f.toLinearMap.restrictScalars (𝓞 D.host.E))) ((s.lat N').map (f'.toLinearMap.restrictScalars (𝓞 D.host.E))) :=
      fun P hP y hy => perO_apply_mem _ P.asIdeal (hAA' P hP) _ _ d (hx P hP) y hy
    have hne : ((cA * cB : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero hA.ne' hB.ne')
    have hxx : x - x' = ((cA * cB : ℕ) : 𝓞 D.host.E) • d := by
      rw [hd, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul D.host.E, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hu : (cA : 𝓞 X.E) • seamHom s (inFr f f' d) ∈ homAt S N N' :=
      Submodule.smul_mem _ _ ((hH d).1 hdH)
    have hm : seamHom s (inFr f f' x) - seamHom s (inFr f f' x') ∈ mulLat cB (homAt S N N') := by
      rw [← seamHom_inFr_sub, hxx, seamHom_inFr_natCast_smul, Nat.cast_mul, mul_comm, mul_smul]
      exact ⟨_, hu, rfl⟩
    show s.σ₀ (Ξ (seamHom s (inFr f f' x))) = s.σ₀ (Ξ (seamHom s (inFr f f' x')))
    rw [← hinv (seamHom s (inFr f f' x')) _ hm, add_sub_cancel]
  · intro z hz
    have h1 : Ξ (seamHom s (inFr f f' z)) ≠ 0 := fun h => hz (by rw [h, map_zero])
    have h2 : (cA : 𝓞 X.E) • seamHom s (inFr f f' z) ∈ homAt S N N' := hsupp _ h1
    have h3 := (hH ((cA : 𝓞 D.host.E) • z)).2 (by rw [seamHom_inFr_natCast_smul]; exact h2)
    rw [Formalism.L2.Col.divLat, Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_mul, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ h3
end GlobalTheory.DatTransport
