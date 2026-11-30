-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.sumFormConcrete_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:40:22.198241+00:00
-- url     : https://prove2.me/submissions/a78a12d5-997b-4c66-b53f-467f0a00f863

import Definitions.hex_ba.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermStep
import Definitions.hex_de.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCFinal
import Theorems.hex_fa.hex_3c.Thm_Formalism_FourierDecayAlt_P_PBC_gsup_all
import Theorems.hex_1f.hex_01.Thm_Formalism_FourierDecayAlt_P_PBC_embV_ne
import Theorems.hex_cf.hex_c3.Thm_Formalism_FourierDecayAlt_P_PBC_embV_inj
import Theorems.hex_e4.hex_85.Thm_Formalism_FourierDecayAlt_P_PBC_nst_eq_nstV
import Theorems.hex_bf.hex_5f.Thm_Formalism_FourierDecayAlt_P_PBC_dlB_pos
import Theorems.hex_bb.hex_05.Thm_Formalism_FourierDecayAlt_P_PBC_germ_step
import Theorems.hex_a5.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBC_mL_nonneg
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hg1 : 0 < S.G.g1) (hg2 : 0 < S.G.g2) (hU : S6.Unram E)
    (hpos : C.ThmPPos S) (hI : KB.IntAll S) (X : ℕ → Fin S.f → ℝ) (hW : ∀ v, KB.WaveLoc S v fun i => X i v)
    (hXt : JC.HidaCurvatureBarriers S X) (Λ : ℕ → ℕ → Fin S.f → ℝ) (hLL : ∀ v, KB.LiftLoc S v fun b s => Λ b s v)
    (hΛt : ∀ b s, 1 ≤ b → 1 ≤ s → b + s ≤ S.G.r + 1 → ∀ v, 0 ≤ Λ b s v ∧ Λ b s v ≤ S.base.szL b s v)
    (hthr : ∀ b s v, 1 ≤ b → 1 ≤ s → 0 < J.thrS S.G S.CA S.de S.de' S.T S.T' S.l b s (S.pl v))
    (hGL : ∀ v, KB.GermLoc S v) (Cs : ℝ) (hCs1 : 1 ≤ Cs) (hCs : SumBound S.f Cs) (B : ℝ) (hB1 : 1 ≤ B)
    (hSz : ∀ b n, 1 ≤ b → 1 ≤ n → ∃ R : ℝ, 0 < R ∧
      (∏ _v : Fin S.f, KB.dlB S b n) * (∏ v, Cs * (1 + (R * thr S b n v / S.g) ^ 2)) / R ^ (2 * S.f) ≤
        B ^ S.f * S.base.vol b n)
    (A : ℝ) (hA1 : 1 ≤ A)
    (hBL : ∀ b s, 1 ≤ b → 1 ≤ s →
        ∃ (_ : DiscreteTopology (latV S (J.LaB E S.g S.G.r b s)))
          (_ : IsZLattice ℝ (latV S (J.LaB E S.g S.G.r b s))),
          ZLattice.covolume (latV S (J.LaB E S.g S.G.r b s)) = ∏ _v : Fin S.f, KB.dlB S b s ∧
          (∃ (Lm : Submodule ℤ (crystallineComparison.V S.f)) (_ : DiscreteTopology Lm) (_ : IsZLattice ℝ Lm),
            ∀ σ ∈ crystallineComparison.dualSet (latV S (J.LaB E S.g S.G.r b s)), (S.g : ℝ) • σ ∈ Lm) ∧
          ∀ Λ : Fin S.f → ℝ, (∀ v, 0 ≤ Λ v ∧ Λ v ≤ thr S b s v) → S.base.vol b s ≤ 1 →
            Summable (fun σ : crystallineComparison.dualSet (latV S (J.LaB E S.g S.G.r b s)) =>
              crystallineComparison.mL C.Kst Λ ((S.g : ℝ) • (σ : crystallineComparison.V S.f))) ∧
            ∑' σ : crystallineComparison.dualSet (latV S (J.LaB E S.g S.G.r b s)),
              crystallineComparison.mL C.Kst Λ ((S.g : ℝ) • (σ : crystallineComparison.V S.f)) ≤ A ^ S.f)
    (C₄ : ℝ) (hCA : A ≤ C₄) (hCB : B ≤ C₄) : JC.SumFormConcrete S C₄ := by
  have hg : 0 < S.g := Nat.mul_pos hg1 hg2
  have hne : Nonempty (Fin S.f) := ⟨S.pl.symm (Classical.arbitrary _)⟩
  have hΛ : ∀ b s, 1 ≤ b → 1 ≤ s → b + s ≤ S.G.r + 1 → ∀ v, 0 ≤ Λ b s v ∧ Λ b s v ≤ thr S b (s + 1) v := by
    intro b s hb hs hbs v
    have := hΛt b s hb hs hbs v
    refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
    show (if b + s ≤ S.G.r + 1 then J.thrS S.G S.CA S.de S.de' S.T S.T' S.l b (s + 1) (S.pl v)
      else 2 * J.thrP S.G S.CA S.de S.de' S.T S.T' S.l b (S.pl v)) = _
    rw [if_pos hbs]; rfl
  have hΛ0 : ∀ b s, 1 ≤ b → 1 ≤ s → b + s ≤ S.G.r + 1 → ∀ v, 0 ≤ Λ b s v :=
    fun b s hb hs hbs v => (hΛ b s hb hs hbs v).1
  have hvol : ∀ b n, 0 ≤ S.base.vol b n := by
    intro b n
    show 0 ≤ (∏ w, J.thrS S.G S.CA S.de S.de' S.T S.T' S.l b n w) ^ 2 /
      (FractionalIdeal.absNorm (S6.dualIdl E S.g (S6.nuBlock S.G.r b n)) : ℝ)
    exact div_nonneg (sq_nonneg _) (by first | exact_mod_cast FractionalIdeal.absNorm_nonneg _ | exact Rat.cast_nonneg.2 (FractionalIdeal.absNorm_nonneg _) | positivity)
  intro ε hε i s hs hsi hir w hw hbud hvolS
  have hir' : i ≤ S.G.r + 1 := hir
  set b := i - s + 1 with hbdef
  have hb : 1 ≤ b := by omega
  have hbi : b + s - 1 = i := by omega

  obtain ⟨P', hP'0, hP'le, hP'⟩ := gsup_all S hpos hI hg X hW Λ hLL hGL hΛ ε hε b hb
    (fun hbr v => hXt b hb hbr v) Cs hCs1 hCs B hB1 (fun n hn => hSz b n hb hn) (hvol b) (s - 1) (by omega)
    (by omega)

  obtain ⟨i1, i2, hcov, ⟨Lm, j1, j2, hLm⟩, hsum⟩ := hBL b s hb (by omega)
  have := i1; have := i2
  have hΛs : ∀ v, 0 ≤ Λ b (s - 1) v ∧ Λ b (s - 1) v ≤ thr S b s v := by
    intro v
    have := hΛ b (s - 1) hb (by omega) (by omega) v
    rwa [show s - 1 + 1 = s by omega] at this
  obtain ⟨hsm, hsle⟩ := hsum (fun v => Λ b (s - 1) v) hΛs hvolS
  have hcnt : S.base.cnt w + s * C.Kst ≤ S.Ntop := by
    have h1 : S.base.cnt w + (s + 1) * S.base.K ≤ S.base.Ntop := hbud
    have h2 : S.base.K = C.Kst := rfl
    have h3 : S.base.Ntop = S.Ntop := rfl
    rw [h2, h3] at h1
    have : s * C.Kst ≤ (s + 1) * C.Kst := Nat.mul_le_mul_right _ (by omega)
    omega
  have hP'' : GSup S ε b (s - 1) P' := hP'
  obtain ⟨θ, hθ, H⟩ := germ_step S hpos hI hg Λ hLL hGL hΛ0 ε hε s hs b hb (by omega) P' hP'' hP'0 w hw hcnt
    (latV S (J.LaB E S.g S.G.r b s)) hsm
  set M := ∑' σ : crystallineComparison.dualSet (latV S (J.LaB E S.g S.G.r b s)),
    crystallineComparison.mL C.Kst (fun v => Λ b (s - 1) v) ((S.g : ℝ) • (σ : crystallineComparison.V S.f))
  have hM0 : 0 ≤ M := tsum_nonneg fun σ => mL_nonneg _ _ (fun v => (hΛs v).1) _
  refine ⟨M * P', ?_, θ, hθ, fun Y hY κ hκ t₀ Ss hS => ?_⟩
  · have hpv : 0 ≤ ∏ m ∈ Finset.Ico 1 s, S.base.vol b m := Finset.prod_nonneg fun m _ => hvol b m
    have e1 : s - 1 + 1 = s := by omega
    rw [e1] at hP'le
    have hC0 : 0 ≤ C₄ := by linarith
    calc M * P' ≤ A ^ S.f * (B ^ (S.f * (s - 1)) * ∏ m ∈ Finset.Ico 1 s, S.base.vol b m) :=
          mul_le_mul hsle hP'le hP'0 (pow_nonneg (by linarith) _)
      _ ≤ C₄ ^ S.f * (C₄ ^ (S.f * (s - 1)) * ∏ m ∈ Finset.Ico 1 s, S.base.vol b m) := by
          gcongr
      _ = C₄ ^ (S.base.f * s) * ∏ m ∈ Finset.Ico 1 s, S.base.vol b m := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          show S.f + S.f * (s - 1) = S.f * s
          have : s = (s - 1) + 1 := by omega
          conv_rhs => rw [this]
          ring
  · have hY' : ∀ h ∈ Y, TB.level h = b - 1 := by
      intro h hh; rw [hY h hh]; omega
    have hmem : ∀ z ∈ Ss.image (embV S), z - embV S t₀ ∈ latV S (J.LaB E S.g S.G.r b s) := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      rw [← map_sub]
      exact Submodule.mem_map_of_mem (hS t ht).2
    have hgd : ∀ z ∈ Ss.image (embV S), Good z := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      exact embV_ne S t (hS t ht).1
    have h1 := H Y hY' κ hκ (embV S t₀) (Ss.image (embV S)) hmem hgd
    rw [hcov, Finset.sum_image fun a _ b _ h => embV_inj S h] at h1
    have hdl : 0 < ∏ _v : Fin S.f, KB.dlB S b s := Finset.prod_pos fun v _ => dlB_pos S hg b s
    have e2 : ∀ t ∈ Ss, (S.base.Nst ε i s w Y κ t t).re =
        (KB.NstV S ε (b + s - 1) s w Y κ (embV S t) (embV S t)).re := by
      intro t _
      rw [hbi, nst_eq_nstV S ε i s hir' w Y κ t]
    rw [Finset.sum_congr rfl e2]
    have e3 : i - s = b - 1 := by omega
    rw [e3]
    have h1' : (∏ _v : Fin S.f, KB.dlB S b s) *
        ∑ x ∈ Ss, (KB.NstV S ε (b + s - 1) s w Y κ ((embV S) x) ((embV S) x)).re ≤
        (∏ _v : Fin S.f, KB.dlB S b s) * ((M * P') *
          ∑ u ∈ S.base.Wb (S.base.cnt w + s * C.Kst), θ u * S.base.N0 ε (b - 1) u Y κ) := by
      rw [← mul_assoc]; exact h1
    exact le_of_mul_le_mul_left h1' hdl
end Formalism.FourierDecayAlt.P.PBC
