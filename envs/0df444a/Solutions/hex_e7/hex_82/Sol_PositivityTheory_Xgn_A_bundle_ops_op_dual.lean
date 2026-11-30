-- Prove2me | solution 1 for PositivityTheory.Xgn.A_bundle_ops.op_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:21:16.912851+00:00
-- url     : https://prove2.me/submissions/60cd0ae4-b761-486a-aee3-2da98e0c7066

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_df.hex_00.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOps
import Theorems.hex_97.hex_29.Thm_PositivityTheory_Xgn_A_bundle_ops_chart_le_loc
import Theorems.hex_c0.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Num_DualLattice_locFree_dual
import Theorems.hex_1e.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Num_Reflexive_exists_uniform_denominator
import Theorems.hex_7c.hex_fc.Thm_PositivityTheory_Xgn_t_bundle_of_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_bundle_ops
variable (O : Type) [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K]
  [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω)
namespace PositivityTheory.Xgn.A_bundle_ops
theorem _root_.solution (N : ℕ) (V : Type) [AddCommGroup V] [Module Ω V] (V₁ : Type) [AddCommGroup V₁]
    [Module Ω V₁] (E : ChartBundle O (mseg x) N V) (β : V →ₗ[Ω] V₁ →ₗ[Ω] Ω)
    (hβ : Function.Bijective β.flip) :
    ∃ F : ChartBundle O (mseg x) N V₁, IsDualLat O x β E.lat F.lat := by
  obtain ⟨hE, hE'⟩ := (PositivityTheory.Xgn.t_bundle_of_family O Ω K ι x N V).2 E
  let Γ : (∀ k, ι k) → AddSubgroup V₁ := fun s =>
    ⨅ v : E.lat s, (chartRing O (mseg x) s).toSubring.toAddSubgroup.comap (β v).toAddMonoidHom
  have hΓ : ∀ s w, w ∈ Γ s ↔ ∀ v ∈ E.lat s, β v w ∈ chartRing O (mseg x) s :=
    fun s w => AddSubgroup.mem_iInf.trans ⟨fun h v hv => h ⟨v, hv⟩, fun h v => h v v.2⟩
  have hL : ∀ s, mseg x s ≠ 0 → LocFree (chartRing O (mseg x) s) N (Γ s) := fun s hs =>
    (DualLattice.locFree_dual _ β hβ N _ _ (hE' s hs) (hΓ s)).1
  obtain ⟨F, h⟩ := (PositivityTheory.Xgn.t_bundle_of_family O Ω K ι x N V₁).1 Γ
    ⟨fun s hs => (hL s hs).1, fun s t hs ht w hw => by
      obtain ⟨m, hm⟩ := Reflexive.exists_uniform_denominator _ N _ (hE' t ht) _ (div_mem x s t)
        (β.flip w) fun v hv => by
          obtain ⟨n, hn⟩ := hE.2 t s ht hs v hv
          have h1 := chart_le_loc x s t hs ((hΓ s w).1 hw _ hn)
          have h2 : (mseg x s / mseg x t) ^ n ∈ loc (chartRing O (mseg x) t) _ (div_mem x s t) :=
            ⟨0, by simpa using pow_mem (div_mem (O := O) x s t) n⟩
          have h3 := mul_mem h2 h1
          have e : (mseg x s / mseg x t) ^ n * β ((mseg x t / mseg x s) ^ n • v) w = β.flip w v := by
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow,
              div_mul_div_cancel₀ ht, div_self hs, one_pow, one_mul, LinearMap.flip_apply]
          rw [e] at h3
          exact h3
      refine ⟨m, (hΓ _ _).2 fun v hv => ?_⟩
      rw [map_smul]
      exact hm v hv⟩ hL
  exact ⟨F, hβ, fun s hs w => by rw [h s hs, hΓ]⟩
end PositivityTheory.Xgn.A_bundle_ops
