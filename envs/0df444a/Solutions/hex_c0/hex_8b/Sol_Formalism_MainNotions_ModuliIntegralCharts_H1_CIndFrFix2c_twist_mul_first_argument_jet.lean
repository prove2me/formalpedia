-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2c.twist_mul_first_argument_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:45:46.944907+00:00
-- url     : https://prove2.me/submissions/2871df67-0dd2-4322-996f-d391b24ee8b1

import Definitions.hex_5d.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffAddSecondThird
import Definitions.hex_54.hex_dd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_MulGenScaleRight
import Definitions.hex_80.hex_0d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSTrunc
import Definitions.hex_c4.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffAddFirstSecond
import Theorems.hex_d8.hex_f4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2c_constantCoeff_add_first_second
import Theorems.hex_9d.hex_2e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2c_twist_mul_first_argument
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_df.hex_4a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndFrFix2b_jetSubstP_psJet
import Theorems.hex_36.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psJet_mul
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_36.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_X
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_de.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_ev_X
import Theorems.hex_23.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_ev_ev
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_7a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_zero
import Theorems.hex_b8.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_hasSubst_pts
import Theorems.hex_4a.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_subst_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2c
open MvPolynomial Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix ReciprocityTheory.ChartRestriction.G.TB Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw FB)
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (ev_ev ev_X hasSubst_pts exp_add subst_exp exp_zero)
section Series
variable {S : Type} [CommRing S] [Algebra ℚ S] {d : ℕ}
end Series
section Jet
variable {S : Type} [CommRing S] [Algebra ℚ S] {d : ℕ}
private lemma mkX_lemma_10 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (s : ι) :
    Ideal.Quotient.mk (Formalism.L2.Pj.orig S ι ^ (m + 1)) (MvPolynomial.X s) =
      psJet m (MvPowerSeries.X s : MvPowerSeries ι S) := by
  unfold Formalism.L2.Pj.psJet
  rw [Ideal.Quotient.eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [zero_add, pow_one]
    refine Ideal.sub_mem _ (Ideal.subset_span ⟨s, rfl⟩) ?_
    exact Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdJet.psTrunc_mem_orig 0 _ (MvPowerSeries.constantCoeff_X s)
  · have hmem : (Finsupp.single s 1 : ι →₀ ℕ) ∈ Formalism.L2.Pj.degLE m := by
      unfold Formalism.L2.Pj.degLE
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨fun i => ⟨if i = s then 1 else 0, by split_ifs <;> omega⟩, Finset.mem_univ _, ?_⟩, ?_⟩
      · ext i
        by_cases h : i = s
        · subst h
          simp
        · simp [h, Ne.symm h, Finsupp.single_apply]
      · rw [Finsupp.sum_single_index rfl]
        exact hm
    have htr : Formalism.L2.Pj.psTrunc m (MvPowerSeries.X s : MvPowerSeries ι S) = MvPolynomial.X s := by
      unfold Formalism.L2.Pj.psTrunc
      rw [Finset.sum_eq_single_of_mem _ hmem
        (fun b _ hb => by rw [MvPowerSeries.coeff_X, if_neg hb, map_zero])]
      rw [MvPowerSeries.coeff_X, if_pos rfl]
      rfl
    rw [htr, sub_self]
    exact Ideal.zero_mem _
private lemma jetSubstP_mk_eq_mk_aeval {κ κ' : Type} (m : ℕ) (φ : κ → MvPolynomial κ' S) (P : MvPolynomial κ S) :
    jetSubstP m φ (Ideal.Quotient.mk (Formalism.L2.Pj.orig S κ ^ (m + 1)) P) =
      Ideal.Quotient.mk (Formalism.L2.Pj.orig S κ' ^ (m + 1))
        (MvPolynomial.aeval (fun i => φ i - MvPolynomial.C (MvPolynomial.constantCoeff (φ i))) P) :=
  rfl
private lemma ccOrig_lemma_12 {κ : Type} (P : MvPolynomial κ S) (hP : P ∈ Formalism.L2.Pj.orig S κ) :
    MvPolynomial.constantCoeff P = 0 := by
  have hle : Formalism.L2.Pj.orig S κ ≤ RingHom.ker (MvPolynomial.constantCoeff (σ := κ) (R := S)) := by
    unfold Formalism.L2.Pj.orig
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  exact hle hP
private lemma mkIn_lemma_13 (G : FGLaw S d) (m : ℕ) (j : Fin d) :
    Ideal.Quotient.mk (Formalism.L2.Pj.orig S (Fin 3 × Fin d) ^ (m + 1)) (psIn d m ![0, 1] (G.F j)) =
      psJet m (G.add (pt S (n := 3) d 0) (pt S d 1) j) := by
  have hcc : ∀ p : Fin 2 × Fin d,
      MvPowerSeries.constantCoeff ((![pt S d 0, pt S d 1] : Fin 2 → Pt S 3 d) p.1 p.2) = 0 := by
    rintro ⟨j', i'⟩
    fin_cases j'
    · exact cc_pt_lemma _ i'
    · exact cc_pt_lemma _ i'
  have hX : ∀ p : Fin 2 × Fin d, Ideal.Quotient.mk (Formalism.L2.Pj.orig S (Fin 3 × Fin d) ^ (m + 1))
      (MvPolynomial.X ((![0, 1] : Fin 2 → Fin 3) p.1, p.2) : MvPolynomial (Fin 3 × Fin d) S) =
        psJet m ((![pt S d 0, pt S d 1] : Fin 2 → Pt S 3 d) p.1 p.2) := by
    rintro ⟨j', i'⟩
    fin_cases j'
    · exact mkX_lemma_10 m _
    · exact mkX_lemma_10 m _
  have e := jetSubstP_psJet (d := d) m
    (fun p : Fin 2 × Fin d => (MvPolynomial.X ((![0, 1] : Fin 2 → Fin 3) p.1, p.2) : MvPolynomial (Fin 3 × Fin d) S))
    (![pt S d 0, pt S d 1] : Fin 2 → Pt S 3 d) hcc (fun p => MvPolynomial.constantCoeff_X S _) hX (G.F j)
  show _ = psJet m (ev (n := 3) ![pt S d 0, pt S d 1] (G.F j))
  rw [← e]
  unfold Formalism.L2.Pj.psJet Formalism.L2.Pj.psIn
  rw [jetSubstP_mk_eq_mk_aeval]
  congr 1
  simp only [MvPolynomial.constantCoeff_X, map_zero, sub_zero]
  have hr : (MvPolynomial.rename fun p : Fin 2 × Fin d => ((![0, 1] : Fin 2 → Fin 3) p.1, p.2) :
      MvPolynomial (Fin 2 × Fin d) S →ₐ[S] MvPolynomial (Fin 3 × Fin d) S) =
      MvPolynomial.aeval fun i : Fin 2 × Fin d => MvPolynomial.X ((![0, 1] : Fin 2 → Fin 3) i.1, i.2) :=
    MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
  rw [hr]
end Jet
section Chart
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S] (y : FrPt Xo c S)
end Chart
end Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2c
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2c
open MvPolynomial Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix ReciprocityTheory.ChartRestriction.G.TB Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2b
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw FB)
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing (ev_ev ev_X hasSubst_pts exp_add subst_exp exp_zero)
variable {S : Type} [CommRing S] [Algebra ℚ S] {d : ℕ}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2c
theorem _root_.solution (G : FGLaw S d) (cc : Fin d → Fin d → S) (m : ℕ) :
    jetSubstP m (fun p : Fin 2 × Fin d => (![fun j => psIn d m ![0, 1] (G.F j), fun j => X ((2 : Fin 3), j)] :
        Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) (psJet m (expP (-bilL G cc))) =
      jetSubstP m (fun p : Fin 2 × Fin d => (![fun j => X ((0 : Fin 3), j), fun j => X ((2 : Fin 3), j)] :
        Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) (psJet m (expP (-bilL G cc))) *
      jetSubstP m (fun p : Fin 2 × Fin d => (![fun j => X ((1 : Fin 3), j), fun j => X ((2 : Fin 3), j)] :
        Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) (psJet m (expP (-bilL G cc))) := by
  have hcc : ∀ (x y : Pt S 3 d), (∀ i, MvPowerSeries.constantCoeff (x i) = 0) →
      (∀ i, MvPowerSeries.constantCoeff (y i) = 0) →
      ∀ p : Fin 2 × Fin d, MvPowerSeries.constantCoeff ((![x, y] : Fin 2 → Pt S 3 d) p.1 p.2) = 0 := by
    intro x y hx hy
    rintro ⟨j', i'⟩
    fin_cases j'
    · exact hx i'
    · exact hy i'
  have hpt : ∀ k : Fin 3, ∀ i, MvPowerSeries.constantCoeff ((pt S d k : Pt S 3 d) i) = 0 :=
    fun k i => cc_pt_lemma k i
  have hXc : ∀ (k k' : Fin 3), ∀ p : Fin 2 × Fin d, MvPolynomial.constantCoeff
      ((![fun j => X (k, j), fun j => X (k', j)] : Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) = 0 := by
    intro k k'
    rintro ⟨j', i'⟩
    fin_cases j'
    · exact MvPolynomial.constantCoeff_X S _
    · exact MvPolynomial.constantCoeff_X S _
  have hXm : ∀ (k k' : Fin 3), ∀ p : Fin 2 × Fin d, Ideal.Quotient.mk (Formalism.L2.Pj.orig S (Fin 3 × Fin d) ^ (m + 1))
      ((![fun j => X (k, j), fun j => X (k', j)] : Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) =
        psJet m ((![pt S d k, pt S d k'] : Fin 2 → Pt S 3 d) p.1 p.2) := by
    intro k k'
    rintro ⟨j', i'⟩
    fin_cases j'
    · exact mkX_lemma_10 m _
    · exact mkX_lemma_10 m _
  have hφ : ∀ p : Fin 2 × Fin d, MvPolynomial.constantCoeff
      ((![fun j => psIn d m ![0, 1] (G.F j), fun j => X ((2 : Fin 3), j)] :
        Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) = 0 := by
    rintro ⟨j', i'⟩
    fin_cases j'
    · show MvPolynomial.constantCoeff (MvPolynomial.rename _ _) = 0
      rw [MvPolynomial.constantCoeff_rename]
      exact ccOrig_lemma_12 _ (Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdJet.psTrunc_mem_orig m _ (G.const i'))
    · exact MvPolynomial.constantCoeff_X S _
  have hmk : ∀ p : Fin 2 × Fin d, Ideal.Quotient.mk (Formalism.L2.Pj.orig S (Fin 3 × Fin d) ^ (m + 1))
      ((![fun j => psIn d m ![0, 1] (G.F j), fun j => X ((2 : Fin 3), j)] :
        Fin 2 → Fin d → MvPolynomial (Fin 3 × Fin d) S) p.1 p.2) =
        psJet m ((![G.add (pt S d 0) (pt S d 1), pt S d 2] : Fin 2 → Pt S 3 d) p.1 p.2) := by
    rintro ⟨j', i'⟩
    fin_cases j'
    · exact mkIn_lemma_13 G m i'
    · exact mkX_lemma_10 m _
  have hA := hcc (G.add (pt S d 0) (pt S d 1)) (pt S d 2) (fun i => constantCoeff_add_first_second G i) (hpt 2)
  rw [jetSubstP_psJet m _ _ hA hφ hmk, jetSubstP_psJet m _ _ (hcc _ _ (hpt 0) (hpt 2)) (hXc 0 2) (hXm 0 2),
    jetSubstP_psJet m _ _ (hcc _ _ (hpt 1) (hpt 2)) (hXc 1 2) (hXm 1 2), twist_mul_first_argument G cc,
    Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdJet.psJet_mul]
end Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix2c
