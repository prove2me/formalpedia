-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.exists_chart_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:54:19.025605+00:00
-- url     : https://prove2.me/submissions/4c5143a2-184b-4eb0-8cf2-3d3f0b20a1fe

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_f8.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedFrameInChart
import Theorems.hex_49.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_ChartFrame_locSub_le_of_mul
import Theorems.hex_02.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_ChartFrame_unitAt_prod__26639a99dc1e
import Theorems.hex_01.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_ChartFrame_exists_dual_family
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
open ChartFrame ChartTie
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (κ : Type) (x : κ → Ω) (r : ℕ) (V : Submodule Ω E) (L : Lat ξ E) (m n : ℕ) (φ : Fin n → Module.Dual Ω E) (b : Fin r → E) (c : κ) (p : Cpt ξ), CoordTie ℤ ξ x → (∀ q : X, genPt ξ ⤳ q) → L.IsVB r V → IsTwistGen ξ x L m φ → (LinearIndependent Ω b ∧ Submodule.span Ω (Set.range b) = V) → InChart ξ x c p → ∃ g ∈ chartSub x c, unitAt ξ p g ∧ ∃ (T : Matrix (Fin r) (Fin r) Ω) (M : Matrix (Fin n) (Fin r) Ω) (N : Matrix (Fin r) (Fin n) Ω), T.det ≠ 0 ∧ (∀ j l, M j l ∈ locSub (chartSub x c) g) ∧ (∀ l j, N l j ∈ locSub (chartSub x c) g) ∧ N * M = 1 ∧ ∀ j l, φ j (b l) = x c ^ m * (M * T) j l := by
  intro X Ω _ ξ E _ _ κ x r V L m n φ b c p hCT _hgen hVB hTw hb hIn
  classical
  obtain ⟨hbli, hbV⟩ := hb
  have hx0 : x c ≠ 0 := by
    unfold GlobalTheory.CompanionTheory.Ar.InChart at hIn
    exact hIn.1
  have hxm : x c ^ m ≠ 0 := pow_ne_zero m hx0
  unfold GlobalTheory.CompanionTheory.Ar.FlagBun.IsTwistGen at hTw
  obtain ⟨hTw1, hTw2⟩ := hTw
  unfold GlobalTheory.CompanionTheory.Ar.Lat.IsVB GlobalTheory.CompanionTheory.Ar.Lat.IsVBOn at hVB
  obtain ⟨U, hpU, b', hb'V, hfr⟩ := hVB p (Set.mem_univ p)
  have hF := hfr p (Set.mem_univ p) hpU
  unfold GlobalTheory.CompanionTheory.Ar.Lat.IsFrameAt at hF
  obtain ⟨hb'li, hLp⟩ := hF
  obtain ⟨w, hw⟩ := exists_dual_family hb'li
  have hcoord : ∀ e ∈ Submodule.span Ω (Set.range b'), e = ∑ k, w k e • b' k := by
    intro e he
    obtain ⟨cf, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 he
    have hwc : ∀ k, w k (∑ i, cf i • b' i) = cf k := by
      intro k
      simp [hw, Matrix.one_apply]
    exact (Finset.sum_congr rfl fun k _ => by rw [hwc k]).symm
  have hbexp : ∀ l, b l = ∑ k, w k (b l) • b' k := fun l =>
    hcoord _ (by rw [hb'V, ← hbV]; exact Submodule.subset_span ⟨l, rfl⟩)
  have hdet : (Matrix.of fun k l => w k (b l)).det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv0, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    apply hv0
    have hsum : ∑ l, v l • b l = 0 := by
      calc ∑ l, v l • b l = ∑ l, v l • ∑ k, w k (b l) • b' k :=
            Finset.sum_congr rfl fun l _ => by rw [← hbexp l]
        _ = ∑ l, ∑ k, (v l * w k (b l)) • b' k := by simp only [Finset.smul_sum, smul_smul]
        _ = ∑ k, ∑ l, (v l * w k (b l)) • b' k := Finset.sum_comm
        _ = ∑ k, (Matrix.mulVec (Matrix.of fun k l => w k (b l)) v) k • b' k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_smul]
            congr 1
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        _ = 0 := by simp [hTv]
    exact funext (Fintype.linearIndependent_iff.1 hbli v hsum)
  have hb'Lp : ∀ k, b' k ∈ L p := fun k => by
    rw [hLp]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hMreg : ∀ j k, φ j (b' k) / x c ^ m ∈ regAt ξ p := fun j k =>
    hTw1 j p c hIn (b' k) (hb'Lp k)
  have hwreg : ∀ l, ∀ e ∈ L p, w l e ∈ regAt ξ p := by
    intro l e he
    rw [hLp] at he
    obtain ⟨cf, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 he
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [Subring.smul_def, map_smul, hw, smul_eq_mul]
    refine mul_mem (cf i).2 ?_
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hN : ∀ l, ∃ gv : Fin n → Ω, (∀ j, gv j ∈ regAt ξ p) ∧
      ∀ e ∈ L p, w l e = ∑ j, gv j * (φ j e / x c ^ m) := fun l =>
    hTw2 p c hIn (w l) (hwreg l)
  choose gv hgvreg hgv using hN
  have hNM : (Matrix.of fun l j => gv l j) * (Matrix.of fun j k => φ j (b' k) / x c ^ m) = 1 := by
    ext l l'
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [← hgv l (b' l') (hb'Lp l'), hw]
  have hreg : ∀ a ∈ regAt ξ p, ∃ s ∈ chartSub x c, unitAt ξ p s ∧ a ∈ locSub (chartSub x c) s := by
    intro a ha
    obtain ⟨s, hs, hsu, hsa⟩ := (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ ℤ κ x hCT c p hIn a).1 ha
    have hs0 : s ≠ 0 := by
      unfold GlobalTheory.CompanionTheory.Ar.unitAt at hsu
      exact hsu.1
    refine ⟨s, by unfold GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.chartSub; exact hs, hsu, ?_⟩
    unfold GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.locSub
    rw [show a = s * a * s⁻¹ by rw [mul_comm s a, mul_assoc, mul_inv_cancel₀ hs0, mul_one]]
    exact mul_mem
      (Subring.subset_closure (Set.mem_union_left _ (by unfold GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.chartSub; exact hsa)))
      (Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _)))
  have hent : ∀ i : (Fin n × Fin r) ⊕ (Fin r × Fin n),
      Sum.elim (fun jk => φ jk.1 (b' jk.2) / x c ^ m) (fun lj => gv lj.1 lj.2) i ∈ regAt ξ p := by
    rintro (⟨j, k⟩ | ⟨l, j⟩)
    · exact hMreg j k
    · exact hgvreg l j
  choose s hsR hsU hsloc using fun i => hreg _ (hent i)
  have hgU : unitAt ξ p (∏ i, s i) := unitAt_prod' _ _ fun i _ => hsU i
  have hgR : (∏ i, s i) ∈ chartSub x c := prod_mem fun i _ => hsR i
  have hg0 : (∏ i, s i) ≠ 0 := by
    have h := hgU
    unfold GlobalTheory.CompanionTheory.Ar.unitAt at h
    exact h.1
  have hmono : ∀ i, locSub (chartSub x c) (s i) ≤ locSub (chartSub x c) (∏ i, s i) := by
    intro i
    have hsplit := Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i)
    rw [← hsplit]
    exact locSub_le_of_mul (hsR i) (prod_mem fun j _ => hsR j) (by rw [hsplit]; exact hg0)
  refine ⟨∏ i, s i, hgR, hgU, Matrix.of fun k l => w k (b l),
    Matrix.of fun j k => φ j (b' k) / x c ^ m, Matrix.of fun l j => gv l j, hdet, ?_, ?_, hNM, ?_⟩
  · intro j k
    simp only [Matrix.of_apply]
    exact hmono _ (hsloc (Sum.inl (j, k)))
  · intro l j
    simp only [Matrix.of_apply]
    exact hmono _ (hsloc (Sum.inr (l, j)))
  · intro j l
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    conv_lhs => rw [hbexp l]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    first
      | (rw [div_mul_eq_mul_div, mul_div_assoc', mul_comm (x c ^ m), mul_div_assoc, div_self hxm,
          mul_one, mul_comm])
      | (field_simp; ring)
      | field_simp
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
