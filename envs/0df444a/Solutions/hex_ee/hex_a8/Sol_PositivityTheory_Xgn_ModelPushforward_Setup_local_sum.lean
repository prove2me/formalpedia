-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelPushforward.Setup.local_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:33:28.051683+00:00
-- url     : https://prove2.me/submissions/476125da-a7ba-4f27-81ec-fe6cd303cf10

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
import Definitions.hex_85.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDim
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5a.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericDimGe
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_de.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalFiniteRank
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_0d.hex_25.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSDivcyclehomloc
import Definitions.hex_7e.hex_1d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelPushforwardFibreDegree
import Theorems.hex_25.hex_5d.Thm_PositivityTheory_Xgn_ModelPushforward_mem_ffield
import Theorems.hex_d1.hex_36.Thm_PositivityTheory_Xgn_ModelPushforward_div_mem_ffield
import Theorems.hex_17.hex_be.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_prime
import Theorems.hex_5c.hex_2d.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_clear
import Theorems.hex_63.hex_93.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_exists_res
import Theorems.hex_35.hex_44.Thm_PositivityTheory_Xgn_ModelPushforward_isVan_ker
import Theorems.hex_60.hex_2f.Thm_PositivityTheory_Xgn_ModelPushforward_IsVan_le_of_le
import Theorems.hex_cd.hex_67.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_max_eq
import Theorems.hex_eb.hex_52.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_isLocalization
import Theorems.hex_96.hex_90.Thm_PositivityTheory_Xgn_ModelPushforward_not_isField_of_integral
import Theorems.hex_32.hex_61.Thm_PositivityTheory_Xgn_ModelPushforward_rank_subring
import Theorems.hex_83.hex_2a.Thm_PositivityTheory_Xgn_ModelPushforward_res_subring
import Theorems.hex_9b.hex_eb.Thm_PositivityTheory_Xgn_ModelPushforward_sum_subring
import Theorems.hex_5a.hex_cc.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_finite
import Theorems.hex_8e.hex_92.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_ffield_frac
import Theorems.hex_a0.hex_b7.Thm_PositivityTheory_Xgn_ModelPushforward_Proj_ffield_le
import Theorems.hex_e9.hex_46.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_proj
import Theorems.hex_b1.hex_77.Thm_PositivityTheory_Xgn_ModelPushforward_Setup_integral
import Theorems.hex_e3.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DegZeroLocResidue_inv_mem_df30a667553b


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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelPushforward
noncomputable section
variable {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {L : Type} [Field L]
  {φ : MRing ι R →+* L} {𝒲 : Set (Ideal (MRing ι R))} {P : Ideal (MRing ι R)}
variable {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
variable {r : MRing ι₀ R →+* MRing ι R}
omit [∀ k, Fintype (ι₀ k)]
namespace PositivityTheory.Xgn.ModelPushforward
namespace Setup
theorem _root_.solution (S : Setup φ P 𝒲) [Fintype 𝒲] (hr : Proj r) {W : Ideal (MRing ι₀ R)}
    (hW : IsMultiProjPrime W) (hPW : P.comap r ≤ W) (hfib : ∀ W' ∈ 𝒲, W'.comap r ∈ ({W} : Set _))
    (hy : ∀ y, IsMultiProjPrime y → P ≤ y → y.comap r ≤ W → y = P ∨ y ∈ 𝒲)
    (hanti : ∀ W₁ ∈ 𝒲, ∀ W₂ ∈ 𝒲, W₁ ≤ W₂ → W₁ = W₂)
    [IsLocalRing (loc (φ.comp r) {W})] [IsNoetherianRing (loc (φ.comp r) {W})]
    (hdim : ringKrullDim (loc (φ.comp r) {W}) = 1)
    (E : 𝒲 → Type) [∀ W', Field (E W')] (ψ : ∀ W', MRing ι R →+* E W')
    (hψ : ∀ (W' : 𝒲) F, ψ W' F = 0 ↔ F ∈ W'.1) (α : L) (hα : α ∈ loc (φ.comp r) {W}) (h0 : α ≠ 0)
    (hα' : ∀ W' : 𝒲, α ∈ loc φ {W'.1}) :
    ∑ W' : 𝒲, Ring.ord (loc φ {W'.1}) ⟨α, hα' W'⟩ *
        (((ffield ((ψ W').comp r)).relfinrank (ffield (ψ W')) : ℕ) : ℕ∞) =
      (((ffield (φ.comp r)).relfinrank (ffield φ) : ℕ) : ℕ∞) *
        Ring.ord (loc (φ.comp r) {W}) ⟨α, hα⟩ := by
  have S₀ := S.proj hr hW hPW
  have hAB := hr.loc_le (φ := φ) hfib
  have hint := S.integral hr hW hPW hfib hy
  have hne : 𝒲.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    refine not_isField_of_integral hAB hdim hint ?_
    rw [hc]
    exact fun b hb => (ffield φ).inv_mem hb
  have hfin := S.finite hne hAB (fun a => by
    rw [← hr.map_C]
    exact (rep_C (φ := φ.comp r) S₀.prime a).mem) hint
  choose e he using fun W' : 𝒲 => S.exists_res W'.2 (ψ W') (hψ W')
  have hv : ∀ W' : 𝒲, IsVan φ 𝒲 W'.1 (RingHom.ker (e W')) := fun W' =>
    isVan_ker W'.2 (hψ W') (he W')
  have hp : ∀ W' : 𝒲, (RingHom.ker (e W')).IsPrime := fun W' => RingHom.ker_isPrime _
  have hcov := S.max_eq hne _ hp hv
  have hsep : ∀ W₁ W₂ : 𝒲, RingHom.ker (e W₁) ≤ RingHom.ker (e W₂) → W₁ = W₂ := fun W₁ W₂ h =>
    Subtype.ext (hanti _ W₁.2 _ W₂.2 (IsVan.le_of_le S W₁.2 W₂.2 (hv W₁) (hv W₂) h))
  have hmax : ∀ W' : 𝒲, (RingHom.ker (e W')).IsMaximal := by
    intro W'
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (hp W').ne_top
    obtain ⟨W'', rfl⟩ := hcov M hM
    obtain rfl := hsep W' W'' hle
    exact hM
  refine sum_subring hAB hdim hfin (fun W' => RingHom.ker (e W')) hmax
    (fun W₁ W₂ h => hsep W₁ W₂ (le_of_eq h)) hcov (fun W' => loc φ {W'.1})
    (fun W' => loc_anti (Set.singleton_subset_iff.mpr W'.2))
    (fun W' => haveI := hp W'; S.isLocalization W'.2 (hv W')) _ (fun W' => ?_) _ ?_ α hα h0
  · refine res_subring hAB hfin (e W') (hmax W') hr.ffield_le (fun a ha => ?_) (fun b => ?_)
      (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨F, G, h⟩ := (mem_loc S₀.prime).mp ha
      obtain ⟨b, hF, hG⟩ := h.hom
      rw [he W' ⟨a, hAB ha⟩ _ _ (h.proj hr hfib)]
      exact div_mem_ffield (φ := (ψ W').comp r) hF hG
    · obtain ⟨F, G, h⟩ := (mem_loc S.prime).mp b.2
      obtain ⟨b', hF, hG⟩ := h.hom
      rw [he W' b _ _ h]
      exact div_mem_ffield hF hG
    · obtain ⟨F, G, h⟩ := mem_ffield.mp hx
      obtain ⟨b, hF, hG⟩ := h.hom
      have hGW : G ∉ W := by
        rw [← Set.mem_singleton_iff.mp (hfib _ W'.2)]
        exact fun hm => h.ne ((hψ W' _).mpr hm)
      have h' : Rep (φ.comp r) {W} _ F G :=
        ⟨⟨b, hF, hG⟩, S₀.ne (Set.mem_singleton W) hG hGW, fun _ h => h ▸ hGW, rfl⟩
      refine ⟨_, h'.mem, ?_⟩
      rw [he W' ⟨_, hAB h'.mem⟩ _ _ (h'.proj hr hfib), h.eq]
      rfl
    · obtain ⟨F, G, h⟩ := mem_ffield.mp hx
      obtain ⟨b, hF, hG⟩ := h.hom
      obtain ⟨u, H, hu, -, hc⟩ := S.clear b (S.mpW _ W'.2)
      refine ⟨⟨_, (hc F hF).mem⟩, ⟨_, (hc G hG).mem⟩, ?_⟩
      have hu0 : ψ W' u ≠ 0 := fun h => hu ((hψ W' u).mp h)
      have hH0 : ψ W' H ≠ 0 := fun h => (hc F hF).avoid _ W'.2 ((hψ W' H).mp h)
      rw [he W' ⟨_, (hc F hF).mem⟩ _ _ (hc F hF), he W' ⟨_, (hc G hG).mem⟩ _ _ (hc G hG), h.eq,
        div_div_div_cancel_right₀ hH0, map_mul, map_mul, mul_div_mul_right _ _ hu0]
  · exact rank_subring hAB hr.ffield_le (fun a ha => loc_anti (Set.empty_subset _) ha)
      (fun a ha => loc_anti (Set.empty_subset _) ha) S₀.ffield_frac S.ffield_frac
end Setup
end PositivityTheory.Xgn.ModelPushforward
