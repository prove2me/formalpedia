-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.eigComp_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:08:21.824319+00:00
-- url     : https://prove2.me/submissions/88b6055a-1175-465a-8ba8-7f352398fa5b

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TorPart_eigSp_comp
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_ne
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_HT_sum_eigProj_eq_one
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
    (hsur : ∀ σ' : 𝓞 E →+* L, ∃ u : E →+* L, u.comp (algebraMap (𝓞 E) E) = σ')
    (ρ : 𝓞 E →+* Module.End L V) (t : E →+* L) (x : V) :
    eigComp ρ (t.comp (algebraMap (𝓞 E) E)) x = HT.eigProj ρ t x := by
  classical
  set σ := t.comp (algebraMap (𝓞 E) E) with hσ
  have hres : ∀ u : E →+* L, u ≠ t → u.comp (algebraMap (𝓞 E) E) ≠ σ := by
    intro u hu h
    exact hu (IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) h)
  have hker : ∀ y ∈ ⨆ σ' ∈ {σ' : 𝓞 E →+* L | σ' ≠ σ}, eigSp ρ σ', HT.eigProj ρ t y = 0 := by
    intro y hy
    have hle : (⨆ σ' ∈ {σ' : 𝓞 E →+* L | σ' ≠ σ}, eigSp ρ σ') ≤ LinearMap.ker (HT.eigProj ρ t) := by
      refine iSup₂_le fun σ' hσ' z hz => ?_
      obtain ⟨u, rfl⟩ := hsur σ'
      rw [eigSp_comp] at hz
      have hut : t ≠ u := by
        rintro rfl
        exact hσ' rfl
      exact HT.LatBasic.eigProj_of_ne hut hz
    exact hle hy
  have hex : ∃ p ∈ eigSp ρ σ, x - p ∈ ⨆ σ' ∈ {σ' : 𝓞 E →+* L | σ' ≠ σ}, eigSp ρ σ' := by
    refine ⟨HT.eigProj ρ t x, ?_, ?_⟩
    · rw [hσ, eigSp_comp]
      exact HT.LatBasic.eigProj_mem ρ t x
    · have h1 := congrArg (fun T : Module.End L V => T x) (HT.sum_eigProj_eq_one L V E ρ hcard)
      simp only [LinearMap.sum_apply, Module.End.one_apply] at h1
      have h2 : x - HT.eigProj ρ t x = ∑ u ∈ Finset.univ.erase t, HT.eigProj ρ u x :=
        sub_eq_of_eq_add' ((Finset.add_sum_erase Finset.univ (fun u => HT.eigProj ρ u x)
          (Finset.mem_univ t)).trans h1).symm
      rw [h2]
      refine sum_mem fun u hu => ?_
      have hut := (Finset.mem_erase.1 hu).1
      have hmem : HT.eigProj ρ u x ∈ eigSp ρ (u.comp (algebraMap (𝓞 E) E)) := by
        rw [eigSp_comp]
        exact HT.LatBasic.eigProj_mem ρ u x
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (hres u hut) hmem)
  unfold eigComp
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have h3 := hker _ h2
  rw [map_sub, sub_eq_zero] at h3
  have h1' : hex.choose ∈ HT.eigSp ρ t := (eigSp_comp ρ t).le h1
  rw [h3, HT.LatBasic.eigProj_of_mem h1']
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
