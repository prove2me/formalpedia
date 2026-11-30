-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.Rel.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:19:11.719855+00:00
-- url     : https://prove2.me/submissions/1e81e0d2-5683-48ef-ac72-db5c336fde89

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_39.hex_58.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow
import Theorems.hex_4d.hex_08.Thm_PositivityTheory_Xgp_c_bm_exists_hom_isValueAt_mon
import Theorems.hex_81.hex_af.Thm_PositivityTheory_Xgp_c_bm_exists_hom_log_mon
import Theorems.hex_e3.hex_29.Thm_PositivityTheory_Xgp_c_bm_exists_hom_ne_of_notMem
import Theorems.hex_67.hex_70.Thm_PositivityTheory_Xgp_c_bm_exists_hom_change_gen
import Theorems.hex_47.hex_f1.Thm_PositivityTheory_Xgp_c_bm_exists_hom_change_base
import Theorems.hex_14.hex_d5.Thm_PositivityTheory_Xgp_c_bm_exists_hom_left_inv_val
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_e9.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_coord_ne
import Theorems.hex_5c.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_detFac_ne_zero
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_map
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorAny_minorIJ_map
import Theorems.hex_71.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul
import Theorems.hex_8c.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minor_stepCols_eq_zero
import Theorems.hex_6c.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_exists_isValueAt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b3.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_mul_d91c22cfe178
import Theorems.hex_6d.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_one_self_03d3c378e4e7
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6
import Theorems.hex_62.hex_97.Thm_PositivityTheory_Xgp_c_bm_exists_hom_detFac_map
import Theorems.hex_60.hex_f0.Thm_PositivityTheory_Xgp_c_bm_exists_hom_pot_base
import Theorems.hex_d0.hex_5b.Thm_PositivityTheory_Xgp_c_bm_exists_hom_pot_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
variable {M}
variable {Gr : FrameData ι Ψ N M.Ω M.blk → Ψ → ((Σ k, baseIdx ι M.blk k) → ℂ) → Matrix (Fin N) (Fin N) ℂ → Prop}
namespace PositivityTheory.Xgp.c_bm_exists_hom
namespace Rel
theorem _root_.solution
    (hgood : ∀ F τ w G, Gr F τ w G → M.IsFrame F ∧ w ∈ mcPts (mCoordIdeal M.x) ∧ M.GoodAt F (mCoordIdeal w) ∧
      IsBlockDiag j G ∧ G.PosDef)
    (hcomp : ∀ F F' τ w G G', Gr F τ w G → Gr F' τ w G' → ∃ Rz : Matrix (Fin N) (Fin N) ℂ,
      (∀ a b, IsValueAt M.x (((F.T τ)⁻¹ * F'.T τ) a b) w (Rz a b)) ∧ Rz.det ≠ 0 ∧ G' = Rzᴴ * G * Rz)
    {p : Ψ × Fin N} {z : (Σ k, ι k) → ℂ} {r r' : ℝ} (h1 : Rel M Gr p z r) (h2 : Rel M Gr p z r') : r = r' := by
  obtain ⟨F, G, hG, h, bh, dh, t, ht, rfl⟩ := h1
  obtain ⟨F', G', hG', h', bh', dh', t', ht', rfl⟩ := h2
  obtain ⟨Rz, hRz, dR, rfl⟩ := hcomp _ _ _ _ _ _ hG hG'
  obtain ⟨hF, hw, gd, bG, pG⟩ := hgood _ _ _ _ hG
  obtain ⟨hF', -, gd', -, -⟩ := hgood _ _ _ _ hG'
  generalize basePart M.blk z = w at *
  have hc : ∀ k, w ⟨k, F.c k⟩ ≠ 0 := fun k => ne_of_notMem (gd.1 k)
  have hc' : ∀ k, w ⟨k, F'.c k⟩ ≠ 0 := fun k => ne_of_notMem (gd'.1 k)
  have hμ := isValueAt_mon hw hc hc' (M.b p)
  have lμ := log_mon hc hc' (M.b p)
  have μ0 : (∏ k, (w ⟨k, F.c k⟩ / w ⟨k, F'.c k⟩) ^ M.b p k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (div_ne_zero (hc k) (hc' k))
  have m0 : (∏ k, M.x ⟨k, F'.c k⟩ ^ M.b p k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (coord_ne hw (hc' k))
  generalize (∏ k, (w ⟨k, F.c k⟩ / w ⟨k, F'.c k⟩) ^ M.b p k) = μ at *
  let RA : Matrix (Fin N) (Fin N) (regRing M.x w) := Matrix.of fun a b => ⟨_, _, hRz a b⟩
  let μA : regRing M.x w := ⟨_, _, hμ⟩
  have eμ : regVal hw μA = μ := valAt_eq hw hμ
  have e1 : RA.map (regRing M.x w).subtype = (F.T p.1)⁻¹ * F'.T p.1 := by ext a b; rfl
  have e2 : RA.map (regVal hw) = Rz := by ext a b; exact valAt_eq hw (hRz a b)
  have bR : IsBlockDiag j Rz := by
    have : IsBlockDiag j RA := fun a b hab =>
      Subtype.ext ((((hF.1 p.1).1.inv (hF.1 p.1).2.isUnit).mul (hF'.1 p.1).1) a b hab)
    exact e2 ▸ this.map _
  rcases ht with ⟨k, a, hk, ha, hz, rfl⟩ | ⟨hk, rfl⟩ <;> rcases ht' with ⟨k', a', hk', ha', hz', rfl⟩ | ⟨hk', rfl⟩
  · obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
    have hi : IsProperStep N j p.2 := by
      by_contra hn
      rw [(M.blk_none p).2 hn] at hk
      cases hk
    have ch : ∀ m I', IsStepRows N j p.2 I' → detFac j p.2 Rz * μ *
        ∑ I, valAt M.x (F.u ⟨k, m⟩ I) w * minorIJ Rz I I' = valAt M.x (F'.u ⟨k, m⟩ I') w := by
      intro m I' hI'
      let uA : Finset (Fin N) → regRing M.x w := fun I => ⟨F.u ⟨k, m⟩ I, exists_isValueAt hw (gd.2.1 _ I).1⟩
      let vA : regRing M.x w := ⟨F'.u ⟨k, m⟩ I', exists_isValueAt hw (gd'.2.1 _ I').1⟩
      have e : detFac j p.2 RA * μA * ∑ I, uA I * minorIJ RA I I' = vA := by
        apply (regRing M.x w).subtype_injective
        simp only [map_mul, map_sum, ← detFac_map, ← minorIJ_map, e1]
        have := change_gen M hF hF' hk m hI'
        show _ * (_ / _) * ∑ I, F.u ⟨k, m⟩ I * _ = F'.u ⟨k, m⟩ I'
        rw [← mul_div_assoc, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ m0]
      have e' := congrArg (regVal hw) e
      simp only [map_mul, map_sum, ← detFac_map, ← minorIJ_map, e2, eμ] at e'
      exact e'
    have ch2 : ∀ m, ∑ I, valAt M.x (F'.u ⟨k, m⟩ I) w * minorIJ h' I (stepCols N j p.2) = detFac j p.2 Rz * μ *
        ∑ I, valAt M.x (F.u ⟨k, m⟩ I) w * minorIJ (Rz * h') I (stepCols N j p.2) := by
      intro m
      simp only [minorIJ_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I' _ => ?_
      by_cases hs : IsStepRows N j p.2 I'
      · rw [← ch m I' hs, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun I _ => by ring
      · simp [minor_stepCols_eq_zero M.j_le h' I' bh' hs]
    have fin : ∀ I, a * minorIJ h I (stepCols N j p.2) =
        a' * detFac j p.2 Rz * μ * minorIJ (Rz * h') I (stepCols N j p.2) := by
      intro I
      by_cases hs : IsStepRows N j p.2 I
      · rw [← left_inv_val M hF hw gd hk bh hs, ← left_inv_val M hF hw gd hk (bR.mul bh') hs, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have := (hz m).symm.trans (hz' m)
        rw [ch2] at this
        linear_combination (valAt M.x (F.u' I ⟨k, m⟩) w) * this
      · rw [minor_stepCols_eq_zero M.j_le h I bh hs, minor_stepCols_eq_zero M.j_le _ I (bR.mul bh') hs]
        simp
    have := pot_step M.j_le p.2 hi pG bG bR dR dh dh' ha ha' μ0 fin
    linarith
  · rw [hk] at hk'; cases hk'
  · rw [hk] at hk'; cases hk'
  · have hi := (M.blk_none p).1 hk
    obtain ⟨v, hv⟩ := exists_isValueAt hw (gd.2.2 p hk).2.1
    obtain ⟨v', hv'⟩ := exists_isValueAt hw (gd.2.2 p hk).2.2
    have v0 : v ≠ 0 := by
      have := isValueAt_mul hv hv'
      rw [mul_inv_cancel₀ (gd.2.2 p hk).1] at this
      have e := (valAt_eq hw this).symm.trans (valAt_eq hw (isValueAt_one_self M.x w))
      exact left_ne_zero_of_mul_eq_one e
    let uA : regRing M.x w := ⟨F.υ p, v, hv⟩
    let vA : regRing M.x w := ⟨F'.υ p, exists_isValueAt hw (gd'.2.2 p hk).2.1⟩
    have e : detFac j p.2 RA * μA * uA = vA := by
      apply (regRing M.x w).subtype_injective
      simp only [map_mul, ← detFac_map, e1]
      have := change_base M hF hF' hk
      show _ * (_ / _) * F.υ p = F'.υ p
      rw [← mul_div_assoc, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ m0]
    have e' := congrArg (regVal hw) e
    simp only [map_mul, ← detFac_map, e2, eμ] at e'
    have e'' : detFac j p.2 Rz * μ * v = valAt M.x (F'.υ p) w := by
      rw [← valAt_eq hw hv]; exact e'
    have d0 := detFac_ne_zero M.j_le p.2 bR dR
    rw [pot_base M.j_le p.2 hi h h' pG bG bR dR, ← e'', valAt_eq hw hv, norm_mul, norm_mul,
      Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 d0) (norm_ne_zero_iff.2 μ0)) (norm_ne_zero_iff.2 v0),
      Real.log_mul (norm_ne_zero_iff.2 d0) (norm_ne_zero_iff.2 μ0)]
    linarith
end Rel
end PositivityTheory.Xgp.c_bm_exists_hom
