-- Prove2me | solution 1 for P2M_UnipMove_MajH_maj_xZ__98ceb695f601
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:34:00.800669+00:00
-- url     : https://prove2.me/submissions/cdd57c77-404b-4bcf-9ef4-c7239eda056b

import Definitions.hex_0c.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_BotMulVecExt
import Definitions.hex_c9.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SignTypeCancelIdentity
import Definitions.hex_c5.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_DotAddRight
import Theorems.hex_c4.hex_17.Thm_UnipMove_MajH_dot_add_right
import Theorems.hex_d6.hex_61.Thm_UnipMove_MajH_re_dot_self
import Theorems.hex_1a.hex_b5.Thm_UnipMove_MajH_nsq_add
import Theorems.hex_a8.hex_04.Thm_UnipMove_MajH_dot_adj
import Theorems.hex_c8.hex_29.Thm_UnipMove_MajH_norm_dot_le
import Theorems.hex_3f.hex_6a.Thm_UnipMove_MajH_key_ineq
import Theorems.hex_cb.hex_ef.Thm_UnipMove_MajH_hpair_ortho
import Theorems.hex_f9.hex_b6.Thm_UnipMove_MajH_hermC_ortho
import Theorems.hex_bb.hex_64.Thm_UnipMove_MajH_mulVec_ext
import Theorems.hex_54.hex_46.Thm_UnipMove_MajH_dot_top_col
import Theorems.hex_85.hex_77.Thm_UnipMove_MajH_dot_bot_col
import Theorems.hex_b6.hex_e0.Thm_UnipMove_MajH_en_mulVec_le
import Theorems.hex_1a.hex_b1.Thm_UnipMove_MajH_en_adj_le
import Theorems.hex_97.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_gramPos_apply
import Theorems.hex_f9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_gramPos_posDef
import Theorems.hex_84.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hermC_ppos_self
import Theorems.hex_ed.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalChartBounds_L_np
import Theorems.hex_55.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalChartBounds_L_pp
import Theorems.hex_d7.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalChartBounds_xZ_mem_dom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace UnipMove.MajH
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.OrthonormalChartBounds UnipMove.GraphH NumberField Complex
open scoped ComplexConjugate Matrix
noncomputable section
section Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
private lemma sum_three_rotate {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (T : α → β → γ → M) :
    ∑ i, ∑ j, ∑ b, T i j b = ∑ b, ∑ i, ∑ j, T i j b :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
private lemma hermC_sum_smul_left_fin_p0 (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E)
    (α : Fin X.p0 → ℂ) (w : Fin X.p0 → Fin r → ℂ) (z : Fin r → ℂ) :
    hermC τ G (∑ a, α a • w a) z = ∑ a, α a * hermC τ G (w a) z := by
  simp only [hermC, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [sum_three_rotate]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring
end Frames
end
end UnipMove.MajH
namespace UnipMove
open ReciprocityTheory.ChartRestriction.G.FD NumberField
end UnipMove
end

set_option autoImplicit false
open UnipMove UnipMove.MajH
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.OrthonormalChartBounds UnipMove.GraphH NumberField Complex
open scoped ComplexConjugate Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace UnipMove.MajH
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) (ho : X.IsOrtho x) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ 1 / 10) {Z : X.Coord} (hZ : X.zN Z ≤ ρ) (τ : X.Ψ) (v : Fin r → ℂ) :
    (1 - ρ) / (1 + ρ) * X.maj x τ v ≤ X.maj (X.xZ x Z) τ v ∧
      X.maj (X.xZ x Z) τ v ≤ (1 + ρ) / (1 - ρ) * X.maj x τ v := by
  have hρ1 : ρ < 1 := by linarith
  have hy : X.xZ x Z ∈ X.dom := xZ_mem_dom X hx ho (by linarith)
  have hdet : IsUnit (mat x τ).det := isUnit_iff_ne_zero.2 (hx τ).1
  obtain ⟨ν, rfl⟩ : ∃ ν, v = mat x τ *ᵥ ν :=
    ⟨(mat x τ)⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩
  have hmy : mat (X.xZ x Z) τ = mat x τ * X.lowBlock Z τ := rfl
  have hcol : ∀ k, col (mat (X.xZ x Z) τ) k = mat x τ *ᵥ col (X.lowBlock Z τ) k := by
    intro k
    ext j
    simp [hmy, col, Matrix.mul_apply, Matrix.mulVec, dotProduct]

  have hpair : ∀ (u : Fin r → ℂ) (d : Fin X.p0),
      hermC τ.1 X.Gm (mat x τ *ᵥ u) (col (mat (X.xZ x Z) τ) (Fin.castLE X.p0_le d)) =
        top X u d - ((Matrix.of (Z τ))ᴴ *ᵥ bot X u) d := by
    intro u d
    rw [hcol, hermC_ortho X ho τ, dot_top_col X Z τ, dot_bot_col X Z τ]

  have hgx : X.gramPos x τ = 1 := by
    ext a b
    simp only [Data.gramPos, Matrix.submatrix_apply, ho τ, Matrix.diagonal_apply, Matrix.one_apply,
      Fin.castLE_inj]
    split_ifs with h
    · simp [sgn]
    · rfl
  have htopx : ∀ a : Fin X.p0,
      hermC τ.1 X.Gm (mat x τ *ᵥ ν) (col (mat x τ) (Fin.castLE X.p0_le a)) = top X ν a := by
    intro a
    rw [hpair_ortho X ho τ ν]
    simp [top, sgn]
  have hposx : X.posPart x τ (mat x τ *ᵥ ν) = nsq (top X ν) := by
    unfold Data.posPart
    rw [hgx, inv_one, ← re_dot_self]
    congr 1
    unfold dot
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Matrix.one_apply_ne (Ne.symm hb)]; ring)
      (by simp), Matrix.one_apply_eq, htopx, mul_one]
  have hhv : (hermC τ.1 X.Gm (mat x τ *ᵥ ν) (mat x τ *ᵥ ν)).re =
      nsq (top X ν) - nsq (bot X ν) := by
    rw [hermC_ortho X ho τ, Complex.sub_re, re_dot_self, re_dot_self]
  have hmajx : X.maj x τ (mat x τ *ᵥ ν) = nsq (top X ν) + nsq (bot X ν) := by
    unfold Data.maj
    rw [hposx, hhv]
    ring

  have hGinv : (X.gramPos (X.xZ x Z) τ)⁻¹ * X.gramPos (X.xZ x Z) τ = 1 := by
    open scoped ComplexOrder in
    exact Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 (X.gramPos_posDef hy τ).isUnit)
  obtain ⟨h', hh'⟩ : ∃ h' : Fin X.p0 → ℂ, ∀ d, h' d =
      hermC τ.1 X.Gm (mat x τ *ᵥ ν) (col (mat (X.xZ x Z) τ) (Fin.castLE X.p0_le d)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin X.p0 → ℂ, ∀ a,
      α a = ∑ b, h' b * (X.gramPos (X.xZ x Z) τ)⁻¹ b a := ⟨_, fun _ => rfl⟩
  have hppos : X.ppos (X.xZ x Z) τ (mat x τ *ᵥ ν) =
      mat x τ *ᵥ (X.lowBlock Z τ *ᵥ ext X α) := by
    rw [Matrix.mulVec_mulVec, ← hmy, mulVec_ext X]
    unfold Data.ppos
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hα]
    simp only [hh']
  have htopP : top X (X.lowBlock Z τ *ᵥ ext X α) = α := by
    funext a
    simp only [top, mulVec_ext X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, L_pp, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hbotP : bot X (X.lowBlock Z τ *ᵥ ext X α) = Matrix.of (Z τ) *ᵥ α := by
    rw [mulVec_ext X]
    funext m
    simp only [bot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, L_np]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  have horth : ∀ d, hermC τ.1 X.Gm (X.ppos (X.xZ x Z) τ (mat x τ *ᵥ ν))
      (col (mat (X.xZ x Z) τ) (Fin.castLE X.p0_le d)) = h' d := by
    intro d
    have hG : ∀ a, hermC τ.1 X.Gm (col (mat (X.xZ x Z) τ) (Fin.castLE X.p0_le a))
        (col (mat (X.xZ x Z) τ) (Fin.castLE X.p0_le d)) = X.gramPos (X.xZ x Z) τ a d :=
      fun a => (X.gramPos_apply _ τ a d).symm
    unfold Data.ppos
    rw [hermC_sum_smul_left_fin_p0]
    simp only [← hh', hG, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : h' d = ∑ b, h' b *
        ((X.gramPos (X.xZ x Z) τ)⁻¹ * X.gramPos (X.xZ x Z) τ) b d := by
      rw [hGinv]
      simp [Matrix.one_apply]
    rw [e]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

  have hcoord : ∀ d, top X ν d - ((Matrix.of (Z τ))ᴴ *ᵥ bot X ν) d =
      α d - ((Matrix.of (Z τ))ᴴ *ᵥ (Matrix.of (Z τ) *ᵥ α)) d := by
    intro d
    have h1 := horth d
    rw [hppos, hpair, hh', hpair, htopP, hbotP] at h1
    exact h1.symm
  obtain ⟨q, hq⟩ : ∃ q, q = bot X ν - Matrix.of (Z τ) *ᵥ α := ⟨_, rfl⟩
  have hs : bot X ν = Matrix.of (Z τ) *ᵥ α + q := by
    rw [hq]
    abel
  have ht : top X ν = α + (Matrix.of (Z τ))ᴴ *ᵥ q := by
    funext d
    have := hcoord d
    rw [hq, Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    linear_combination this

  have hposy0 : X.posPart (X.xZ x Z) τ (mat x τ *ᵥ ν) =
      (hermC τ.1 X.Gm (X.ppos (X.xZ x Z) τ (mat x τ *ᵥ ν)) (mat x τ *ᵥ ν)).re :=
    (congrArg Complex.re (X.hermC_ppos_self τ (X.xZ x Z) (mat x τ *ᵥ ν))).symm
  have hposy : X.posPart (X.xZ x Z) τ (mat x τ *ᵥ ν) =
      nsq α - nsq (Matrix.of (Z τ) *ᵥ α) := by
    rw [hposy0, hppos, hermC_ortho X ho τ, htopP, hbotP, ht, hs, dot_add_right, dot_add_right,
      ← dot_adj]
    simp only [Complex.sub_re, Complex.add_re, re_dot_self]
    ring
  have hmajy : X.maj (X.xZ x Z) τ (mat x τ *ᵥ ν) =
      2 * (nsq α - nsq (Matrix.of (Z τ) *ᵥ α)) - (nsq (top X ν) - nsq (bot X ν)) := by
    unfold Data.maj
    rw [hposy, hhv]
  have hen2 : ∀ {n : ℕ} (u : Fin n → ℂ), en u ^ 2 = nsq u := fun u => by
    rw [show en u = Real.sqrt (nsq u) by simp [en, nsq, EuclideanSpace.norm_eq],
      Real.sq_sqrt (show 0 ≤ nsq u from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hnt : nsq (top X ν) = en α ^ 2 + en ((Matrix.of (Z τ))ᴴ *ᵥ q) ^ 2 +
      2 * (dot (Matrix.of (Z τ) *ᵥ α) q).re := by
    rw [ht, nsq_add, ← dot_adj, hen2, hen2]
  have hns : nsq (bot X ν) = en (Matrix.of (Z τ) *ᵥ α) ^ 2 + en q ^ 2 +
      2 * (dot (Matrix.of (Z τ) *ᵥ α) q).re := by
    rw [hs, nsq_add, hen2, hen2]
  have hu := en_mulVec_le X Z τ hρ0.le hZ α
  have hw := en_adj_le X Z τ hρ0.le hZ q
  have hD1 : |(dot (Matrix.of (Z τ) *ᵥ α) q).re| ≤ en (Matrix.of (Z τ) *ᵥ α) * en q :=
    (Complex.abs_re_le_norm _).trans (norm_dot_le _ _)
  have hD2 : |(dot (Matrix.of (Z τ) *ᵥ α) q).re| ≤ en α * en ((Matrix.of (Z τ))ᴴ *ᵥ q) := by
    rw [dot_adj]
    exact (Complex.abs_re_le_norm _).trans (norm_dot_le _ _)
  have hn0 : ∀ {n : ℕ} (u : Fin n → ℂ), 0 ≤ en u := fun u => norm_nonneg _
  obtain ⟨k1, k2⟩ := key_ineq (hn0 α) (hn0 q) (hn0 _) (hn0 _) hρ0 hρ1 hu hw hD1 hD2
  rw [hmajx, hmajy, hnt, hns, ← hen2 α, ← hen2 (Matrix.of (Z τ) *ᵥ α)]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [k1]
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [k2]
end UnipMove.MajH
