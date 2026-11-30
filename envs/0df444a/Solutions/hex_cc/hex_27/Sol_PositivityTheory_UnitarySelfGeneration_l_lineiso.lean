-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.l_lineiso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:40:00.276482+00:00
-- url     : https://prove2.me/submissions/94357552-9eb0-4da4-9a0a-7cfb3dbbc29b

import Mathlib
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_a4.hex_68.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LLineiso
import Theorems.hex_51.hex_71.Thm_PositivityTheory_UnitarySelfGeneration_ll_mul
import Theorems.hex_c0.hex_87.Thm_PositivityTheory_UnitarySelfGeneration_ll_sub
import Theorems.hex_59.hex_52.Thm_PositivityTheory_UnitarySelfGeneration_ll_Xpow
import Theorems.hex_16.hex_15.Thm_PositivityTheory_UnitarySelfGeneration_ll_mon
import Theorems.hex_57.hex_09.Thm_PositivityTheory_UnitarySelfGeneration_ll_mon_notMem
import Theorems.hex_67.hex_8e.Thm_PositivityTheory_UnitarySelfGeneration_ll_aeval_mon
import Theorems.hex_c7.hex_3c.Thm_PositivityTheory_UnitarySelfGeneration_ll_mon_add
import Theorems.hex_43.hex_30.Thm_PositivityTheory_UnitarySelfGeneration_ll_mem_of_zero
import Theorems.hex_0c.hex_4a.Thm_PositivityTheory_UnitarySelfGeneration_ll_zero_of_mem
import Theorems.hex_1a.hex_43.Thm_PositivityTheory_UnitarySelfGeneration_ll_shift
import Theorems.hex_48.hex_2c.Thm_PositivityTheory_UnitarySelfGeneration_ll_prime
import Theorems.hex_c7.hex_3f.Thm_PositivityTheory_UnitarySelfGeneration_ll_ratio
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_30.hex_83.Thm_GlobalTheory_T_prime_chart_existsUnique_point
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open PositivityTheory PositivityTheory.UnitarySelfGeneration
set_option linter.unusedSectionVars false
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat ξ E) (a a' : K → ℤ) (e₀ : E) (ρ : Ω), CoordTie ℤ ξ (fun c' : (k : K) → ι k => ∏ k, y ⟨k, c' k⟩) → Birational y → (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → L.IsDegOn Set.univ y a e₀ → L.IsDegOn Set.univ y a' (ρ • e₀) → ∃ f g : MRing ι, IsLineIso (mCoordIdeal y) a a' f g ∧ aeval y f = ρ * aeval y g := by
  intro X Ω _ ξ K _ ι _ y E _ _ L a a' e₀ ρ htie hbir hy hL hL'
  have hρ : ρ ≠ 0 := by
    rintro rfl
    exact hL'.1 (zero_smul _ _)
  choose c₀ hc₀ using hy
  have hz : ∀ (c : ∀ k, ι k), (∀ k, y ⟨k, c k⟩ ≠ 0) → ∀ b : K → ℤ, ∏ k, y ⟨k, c k⟩ ^ b k ≠ 0 :=
    fun c hc b => Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hc k)
  have hm : ∀ (c : ∀ k, ι k), (∀ k, y ⟨k, c k⟩ ≠ 0) → ∀ b : K → ℕ, aeval y (llMon c b) ≠ 0 :=
    fun c hc b => by
      rw [ll_aeval_mon]
      exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k)
  obtain ⟨d, G, H, hG, hH, hH0, hGH⟩ :=
    hbir (ρ * (∏ k, y ⟨k, c₀ k⟩ ^ a' k) / ∏ k, y ⟨k, c₀ k⟩ ^ a k)
  set pos : K → ℕ := fun k => (a k - a' k).toNat with hpos
  set neg : K → ℕ := fun k => (a' k - a k).toNat with hneg
  have hf : IsMultiHomog (G * llMon c₀ pos) (d + pos) := ll_mul hG (ll_mon _ _)
  have hg : IsMultiHomog (H * llMon c₀ neg) (d + neg) := ll_mul hH (ll_mon _ _)
  have hfg : aeval y (G * llMon c₀ pos) = ρ * aeval y (H * llMon c₀ neg) := by
    have h1 := ll_shift y c₀ hc₀ a a'
    have h2 := hz c₀ hc₀ a
    rw [map_mul, map_mul, hGH]
    field_simp
    linear_combination h1
  have hg0 : aeval y (H * llMon c₀ neg) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hH0 (hm c₀ hc₀ _)
  refine ⟨G * llMon c₀ pos, H * llMon c₀ neg, ⟨⟨d + pos, d + neg, hf, hg, fun k => ?_⟩, fun h => ?_,
    fun h => hg0 (ll_zero_of_mem y h), fun W hW hPW hr => ?_⟩, hfg⟩
  · simp only [Pi.add_apply, hpos, hneg]
    omega
  · have := ll_zero_of_mem y h
    rw [hfg] at this
    exact mul_ne_zero hρ hg0 this
  generalize G * llMon c₀ pos = f at hf hfg ⊢
  generalize H * llMon c₀ neg = g at hg hfg ⊢
  choose c hc using hr
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := by
    classical
    intro k h0
    refine hc k (hPW (ll_mem_of_zero y (α := Pi.single k 1) ?_ (by simpa using h0)))
    simpa using ll_Xpow k (c k) 1
  obtain ⟨I, hI, hIW⟩ := ll_prime y c hyc hW hPW hc
  have hxc : (fun c' : (k : K) → ι k => ∏ k, y ⟨k, c' k⟩) c ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hyc k
  obtain ⟨p, ⟨hp, hpI⟩, -⟩ := GlobalTheory.T.prime_chart_existsUnique_point X Ω ξ ℤ _ _ htie c hxc I hI
  have e1 := hL.2 p trivial c hp
  have e2 := hL'.2 p trivial c hp
  rw [smul_smul] at e2
  have hA := hz c hyc a
  have hA' := hz c hyc a'
  set w : Ω := ((∏ k, y ⟨k, c k⟩ ^ a' k) * ρ) / ∏ k, y ⟨k, c k⟩ ^ a k with hw
  have hw1 : w ∈ regAt ξ p := ll_ratio _ hL.1 hA (e2.symm.trans e1).le
  have hw2 : w⁻¹ ∈ regAt ξ p := by
    rw [hw, inv_div]
    exact ll_ratio _ hL.1 (mul_ne_zero hA' hρ) (e1.symm.trans e2).le
  have hw0 : w ≠ 0 := div_ne_zero (mul_ne_zero hA' hρ) hA
  obtain ⟨s, hs, hsu, hsw⟩ := (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ ℤ _ _ htie c p hp w).1 hw1
  have htu : unitAt ξ p (s * w) := ⟨mul_ne_zero hsu.1 hw0, mul_mem hsu.2.1 hw1, by
    rw [mul_inv]
    exact mul_mem hsu.2.2 hw2⟩
  obtain ⟨S, α, hS, hSW⟩ := hIW ⟨s, hs⟩ ((hpI ⟨s, hs⟩).2 hsu)
  obtain ⟨T, β, hT, hTW⟩ := hIW ⟨s * w, hsw⟩ ((hpI ⟨s * w, hsw⟩).2 htu)
  refine ⟨S * llMon c (β + neg), T * llMon c (α + pos),
    fun h => (hW.mem_or_mem h).elim hSW (ll_mon_notMem hW c hc _),
    fun h => (hW.mem_or_mem h).elim hTW (ll_mon_notMem hW c hc _), ?_⟩
  have h1 := ll_mul (ll_mul hS.1 (ll_mon c (β + neg))) hf
  have h2 := ll_mul (ll_mul hT.1 (ll_mon c (α + pos))) hg
  have h3 : β + (α + pos) + (d + neg) = α + (β + neg) + (d + pos) := by abel
  rw [h3] at h2
  refine ll_mem_of_zero y (ll_sub h1 h2) ?_
  have h4 := ll_shift y c hyc a a'
  have h5 : w * aeval y (llMon c pos) = ρ * aeval y (llMon c neg) := by
    rw [hw]
    field_simp
    linear_combination h4
  have hS2 : aeval y S = s * aeval y (llMon c α) := hS.2
  have hT2 : aeval y T = s * w * aeval y (llMon c β) := hT.2
  simp only [map_sub, map_mul, ll_mon_add, hS2, hT2, hfg]
  linear_combination (-(s * aeval y (llMon c α) * aeval y (llMon c β) * aeval y g)) * h5
end PositivityTheory.UnitarySelfGeneration
