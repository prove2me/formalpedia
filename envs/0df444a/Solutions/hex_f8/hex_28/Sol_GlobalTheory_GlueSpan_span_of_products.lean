-- Prove2me | solution 1 for GlobalTheory.GlueSpan.span_of_products
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:12:25.373098+00:00
-- url     : https://prove2.me/submissions/417aacb1-e6a3-415a-a677-4462da858410

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RdIndepOfLawsM
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_13.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearRelationSectionsSpanEqStatement
import Definitions.hex_fd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvalAtNeZero
import Theorems.hex_97.hex_8f.Thm_Formalism_L2_Pj_rdU_mem_offZero
import Theorems.hex_ca.hex_18.Thm_Formalism_L2_Pj_rdU_mul
import Theorems.hex_44.hex_bd.Thm_Formalism_L2_Pj_sec_mul
import Theorems.hex_7b.hex_87.Thm_GlobalTheory_GlueSpan_exists_rdU_t_ne_zero
import Theorems.hex_ec.hex_ff.Thm_GlobalTheory_GlueSpan_glue_frPt
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_T_linear_relation_sections_span_eq
import Theorems.hex_67.hex_73.Thm_GlobalTheory_rdIndep_of_lawsM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.GlueSpan
theorem solution : ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ j, Formalism.L2.Pj.InR D j → ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ → ∀ (a b : (D.host.E →+* ℂ) × ℕ → ℕ) (n m N : ℕ) (t : Fin N → Rul (T.Q.Xo j) T.Q.c), Dom a n → Dom b m → (∀ i, t i ∈ sec (T.Q.Xo j) T.Q.c b m) → (∀ (p : TRing T.Q.c.F) (y : FrPt (T.Q.Xo j) T.Q.c p.R), Ideal.span (Set.range fun i => t i p y) = ⊤) → ∀ P ∈ offZero (T.U j σ).X, (∀ i, P * rdU (T.U j σ) (t i) ∈ Submodule.span ℂ (rdU (T.U j σ) '' (sec (T.Q.Xo j) T.Q.c (a + b) (n + m) : Set (Rul (T.Q.Xo j) T.Q.c)))) → P ∈ Submodule.span ℂ (rdU (T.U j σ) '' (sec (T.Q.Xo j) T.Q.c a n : Set (Rul (T.Q.Xo j) T.Q.c))) := by
  intro D T hT j hj σ hσ a b n m N t ha hb ht hunit P hP hPt

  have hrep : ∀ i, ∃ (L : ℕ) (cf : Fin L → ℂ) (g : Fin L → Rul (T.Q.Xo j) T.Q.c),
      (∀ l, g l ∈ sec (T.Q.Xo j) T.Q.c (a + b) (n + m)) ∧
      ∑ l, cf l • rdU (T.U j σ) (g l) = P * rdU (T.U j σ) (t i) := by
    intro i
    obtain ⟨L, cf, g, hg⟩ := Submodule.mem_span_set'.1 (hPt i)
    choose g' hg' hg'e using fun l => (g l).2
    exact ⟨L, cf, g', hg', by rw [← hg]; simp [hg'e]⟩
  choose L cf g hg hsum using hrep

  let κ := Σ i : Fin N, Fin (L i)
  let A : κ → Fin N × Fin N → Rul (T.Q.Xo j) T.Q.c := fun q e =>
    (if q.1 = e.1 then g q.1 q.2 * t e.2 else 0) - (if q.1 = e.2 then g q.1 q.2 * t e.1 else 0)
  have hA : ∀ q e, A q e ∈ sec (T.Q.Xo j) T.Q.c (a + b + b) (n + m + m) := by
    intro q e
    have hm : ∀ i', g q.1 q.2 * t i' ∈ sec (T.Q.Xo j) T.Q.c (a + b + b) (n + m + m) :=
      fun i' => sec_mul _ _ _ _ _ _ (hg q.1 q.2) (ht i')
    refine Submodule.sub_mem _ ?_ ?_ <;> split_ifs <;> first | exact hm _ | exact Submodule.zero_mem _
  have hdom : Dom (a + b + b) (n + m + m) :=
    ⟨fun τ => ((ha.1 τ).add (hb.1 τ)).add (hb.1 τ), (ha.2.add hb.2).add hb.2⟩

  have hrow : ∀ (z : κ → ℂ) (e : Fin N × Fin N), ∑ q, z q • rdU (T.U j σ) (A q e) =
      (∑ l, z ⟨e.1, l⟩ • rdU (T.U j σ) (g e.1 l)) * rdU (T.U j σ) (t e.2) -
      (∑ l, z ⟨e.2, l⟩ • rdU (T.U j σ) (g e.2 l)) * rdU (T.U j σ) (t e.1) := by
    intro z e
    have h1 : ∀ q : κ, z q • rdU (T.U j σ) (A q e) =
        (if q.1 = e.1 then z q • (rdU (T.U j σ) (g q.1 q.2) * rdU (T.U j σ) (t e.2)) else 0) -
        (if q.1 = e.2 then z q • (rdU (T.U j σ) (g q.1 q.2) * rdU (T.U j σ) (t e.1)) else 0) := by
      intro q
      simp only [A]
      split_ifs <;> simp [map_sub, rdU_mul, smul_sub]
    simp only [h1, Finset.sum_sub_distrib]
    congr 1
    · rw [Fintype.sum_sigma, Finset.sum_eq_single e.1 (fun i' _ hi' => by simp [hi']) (by simp)]
      simp [Finset.sum_mul, smul_mul_assoc]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single e.2 (fun i' _ hi' => by simp [hi']) (by simp)]
      simp [Finset.sum_mul, smul_mul_assoc]
  let z : κ → ℂ := fun q => cf q.1 q.2
  have hz : ∀ e, ∑ q, z q • rdU (T.U j σ) (A q e) = 0 := by
    intro e
    rw [hrow]
    show (∑ l, cf e.1 l • rdU (T.U j σ) (g e.1 l)) * rdU (T.U j σ) (t e.2) -
      (∑ l, cf e.2 l • rdU (T.U j σ) (g e.2 l)) * rdU (T.U j σ) (t e.1) = 0
    rw [hsum, hsum]; ring
  have hzspan := GlobalTheory.T.linear_relation_sections_span_eq D T j σ (GlobalTheory.rdIndep_of_lawsM D T.toCore hT.toLawsM j hj σ hσ) _ _ hdom κ (Fin N × Fin N) A hA z hz

  let S := Submodule.span ℂ (rdU (T.U j σ) '' (sec (T.Q.Xo j) T.Q.c a n : Set (Rul (T.Q.Xo j) T.Q.c)))
  let Z : Submodule ℂ (κ → ℂ) :=
    { carrier := {z | ∃ Q ∈ S, ∀ i, Q * rdU (T.U j σ) (t i) = ∑ l, z ⟨i, l⟩ • rdU (T.U j σ) (g i l)}
      zero_mem' := ⟨0, S.zero_mem, fun i => by simp⟩
      add_mem' := by
        rintro z1 z2 ⟨Q1, hQ1, e1⟩ ⟨Q2, hQ2, e2⟩
        exact ⟨Q1 + Q2, S.add_mem hQ1 hQ2, fun i => by
          simp only [add_mul, e1, e2, Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro c z1 ⟨Q1, hQ1, e1⟩
        exact ⟨c • Q1, S.smul_mem c hQ1, fun i => by
          simp only [smul_mul_assoc, e1, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]⟩ }
  have hle : Submodule.span ℂ ((fun c : κ → T.Q.c.F => fun k => σ (c k)) ''
      {c | ∀ e, ∑ k, c k • A k e = 0}) ≤ Z := by
    rw [Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    let g' : Fin N → Rul (T.Q.Xo j) T.Q.c := fun i => ∑ l, c ⟨i, l⟩ • g i l
    have hg' : ∀ i, g' i ∈ sec (T.Q.Xo j) T.Q.c (a + b) (n + m) :=
      fun i => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hg i l)
    have hcomp : ∀ i i', g' i * t i' = g' i' * t i := by
      intro i i'
      have hrowR : ∑ q, c q • A q (i, i') = g' i * t i' - g' i' * t i := by
        have h1 : ∀ q : κ, c q • A q (i, i') =
            (if q.1 = i then c q • (g q.1 q.2 * t i') else 0) -
            (if q.1 = i' then c q • (g q.1 q.2 * t i) else 0) := by
          intro q
          simp only [A]
          split_ifs <;> simp [smul_sub]
        simp only [h1, Finset.sum_sub_distrib]
        congr 1
        · rw [Fintype.sum_sigma, Finset.sum_eq_single i (fun i'' _ hi'' => by simp [hi'']) (by simp)]
          simp [g', Finset.sum_mul, smul_mul_assoc]
        · rw [Fintype.sum_sigma, Finset.sum_eq_single i' (fun i'' _ hi'' => by simp [hi'']) (by simp)]
          simp [g', Finset.sum_mul, smul_mul_assoc]
      have := hc (i, i')
      rw [hrowR] at this
      exact sub_eq_zero.1 this
    obtain ⟨h, hh, hht⟩ := glue_frPt D T j a b n m N t g' ht hunit hg' hcomp
    refine ⟨rdU (T.U j σ) h, Submodule.subset_span ⟨h, hh, rfl⟩, fun i => ?_⟩
    rw [← rdU_mul, hht]
    simp [g', map_sum, map_smulₛₗ]
  obtain ⟨Q, hQ, hQe⟩ := hle hzspan

  have hQoff : Q ∈ offZero (T.U j σ).X := by
    refine (Submodule.span_le.2 ?_) hQ
    rintro _ ⟨f, _, rfl⟩
    exact rdU_mem_offZero _ f
  have hPQ : P = Q := by
    funext k x
    by_cases hx : x ∈ ((T.U j σ).X k).dom
    · obtain ⟨i, hi⟩ := exists_rdU_t_ne_zero D T hT j hj σ hσ N t hunit k x hx
      have e1 := congrFun (congrFun (hQe i) k) x
      have e2 := congrFun (congrFun (hsum i) k) x
      have : Q k x * rdU (T.U j σ) (t i) k x = P k x * rdU (T.U j σ) (t i) k x := by
        rw [show Q k x * rdU (T.U j σ) (t i) k x = (Q * rdU (T.U j σ) (t i)) k x from rfl, e1,
          show P k x * rdU (T.U j σ) (t i) k x = (P * rdU (T.U j σ) (t i)) k x from rfl, ← e2]
      exact (mul_right_cancel₀ hi this).symm
    · rw [hP k x hx, hQoff k x hx]
  rw [hPQ]; exact hQ
