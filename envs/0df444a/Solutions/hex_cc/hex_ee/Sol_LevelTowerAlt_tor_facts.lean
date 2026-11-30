-- Prove2me | solution 1 for LevelTowerAlt.tor_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:48:23.085983+00:00
-- url     : https://prove2.me/submissions/a6043ca3-f730-41a2-bc5f-2e49c73e76a8

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg
import Theorems.hex_d2.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_eigComp_comp
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_eigSp_comp
import Theorems.hex_73.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_map_eigenLat
import Theorems.hex_51.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_phi_apply
import Theorems.hex_f0.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_phi_injective
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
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
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)
open TorPart
namespace LevelTowerAlt
theorem _root_.solution [Fintype Ψ] (hΨ : 2 * Fintype.card Ψ = Module.finrank ℚ E) {r : ℕ} {v : Fin r → V}
    (hv : IsOFamily A.ρ A.I v) (s : Ψ ⊕ Ψ) :
    LinearIndependent L (fun a => eigComp A.ρ (A.σ s) (v a)) ∧
      (∀ a, eigComp A.ρ (A.σ s) (v a) ∈ eigSp A.ρ (A.σ s)) ∧
      (∀ a, eigComp A.ρ (A.σ s) (v a) ∈ Submodule.span L (A.I : Set V)) ∧
      ∀ x ∈ A.tor s, x ∈ Submodule.span L (Set.range fun a => eigComp A.ρ (A.σ s) (v a)) := by
  classical
  have hres : Function.Bijective (fun t : E →+* L => t.comp (algebraMap (𝓞 E) E)) := by
    refine ⟨fun a b h => IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) h, fun g => ?_⟩
    obtain ⟨q, rfl⟩ := A.σ_bij.2 g
    exact ⟨IsFractionRing.lift (A.σ_inj q), RingHom.ext fun x => IsFractionRing.lift_algebraMap (A.σ_inj q) x⟩
  have hfin1 : Finite (𝓞 E →+* L) := Finite.of_surjective A.σ A.σ_bij.2
  have hfin2 : Finite (E →+* L) := Finite.of_injective _ hres.1
  letI : Fintype (E →+* L) := Fintype.ofFinite _
  have hcard : Fintype.card (E →+* L) = Module.finrank ℚ E := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective _ hres),
      ← Nat.card_congr (Equiv.ofBijective _ A.σ_bij), ← hΨ, Nat.card_eq_fintype_card,
      Fintype.card_sum]
    ring
  obtain ⟨t, ht⟩ := hres.2 (A.σ s)
  change t.comp (algebraMap (𝓞 E) E) = A.σ s at ht
  have hsur : ∀ σ' : 𝓞 E →+* L, ∃ u : E →+* L, u.comp (algebraMap (𝓞 E) E) = σ' := hres.2
  have hc : ∀ a, eigComp A.ρ (A.σ s) (v a) = HT.eigProj A.ρ t (v a) := fun a => by
    rw [← ht, eigComp_comp hcard hsur]
  have htor : A.tor s = Submodule.span (𝓞 L) (A.I : Set V) ⊓ (HT.eigSp A.ρ t).restrictScalars (𝓞 L) := by
    rw [LinPt.tor, ← ht, eigSp_comp]
  simp only [hc]
  refine ⟨?_, fun a => ?_, fun a => ?_, fun x hx => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    have h := phi_injective hcard A.ρ hv A.I_stable A.I_basis t (a₁ := g) (a₂ := 0)
      (by rw [phi_apply, hg, map_zero])
    rw [h]
    rfl
  · rw [← ht, eigSp_comp]
    exact HT.LatBasic.eigProj_mem A.ρ t _
  · simp only [HT.eigProj, LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (A.I_stable _ _ (hv.1 a)))
  · rw [htor, ← map_eigenLat hcard A.ρ hv A.I_stable A.I_basis t] at hx
    obtain ⟨w, -, rfl⟩ := hx
    rw [phi_apply]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
end LevelTowerAlt
