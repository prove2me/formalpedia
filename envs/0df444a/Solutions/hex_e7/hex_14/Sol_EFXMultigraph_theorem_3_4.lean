-- Prove2me | solution 1 for EFXMultigraph.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:38:57.52491+00:00
-- url     : https://prove2.me/submissions/ac1c9678-fc8a-465a-92ca-0fdd2ca0f8e3

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_39.hex_ac.Thm_EFXMultigraph_unitBundles_poly
import Theorems.hex_f6.hex_a3.Thm_EFXMultigraph_alg4_poly
import Theorems.hex_06.hex_2f.Thm_EFXMultigraph_lemma_6_1
import Theorems.hex_89.hex_fa.Thm_EFXMultigraph_lemma_7_6
import Theorems.hex_61.hex_54.Thm_EFXMultigraph_corollary_D_3
import Theorems.hex_45.hex_0d.Thm_EFXMultigraph_corollary_E_14
import Theorems.hex_b8.hex_65.Thm_EFXMultigraph_lemma_F_1
import Theorems.hex_45.hex_86.Thm_EFXMultigraph_lemma_G_10
import Theorems.hex_50.hex_3d.Thm_EFXMultigraph_lemma_H_3_poly
import Theorems.hex_7a.hex_aa.Thm_EFXMultigraph_lemma_8_2

set_option autoImplicit false

open Classical

namespace EFXMultigraph.Main

open EFXMultigraph

lemma caseA_poly : PolyTimeEFXFrom fun n m I U X => InMainCaseA U X := by
  refine PolyTimeEFXFrom.mono lemma_6_1 ?_
  rintro n m I U X - ⟨hS, i, j, k, l, hnd, hki, hlj, hj, hi⟩
  refine ⟨hS.2, k, i, l, j, ?_, hki, hlj, hj, hi⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at hnd ⊢
  grind

lemma cases_poly : PolyTimeEFXFrom fun n m I U X => IsSimpleHeightOne U X := by
  have h1 : PolyTimeEFXFrom fun n m I U X => InMainCaseA U X ∨ InMainCaseB U X :=
    PolyTimeEFXFrom.or caseA_poly lemma_7_6
  have h2 : PolyTimeEFXFrom fun n m I U X =>
      (InMainCaseA U X ∨ InMainCaseB U X) ∨ InMainCaseC U X :=
    PolyTimeEFXFrom.or h1 corollary_D_3
  have h3 : PolyTimeEFXFrom fun n m I U X =>
      ((InMainCaseA U X ∨ InMainCaseB U X) ∨ InMainCaseC U X) ∨ InMainCaseD U X :=
    PolyTimeEFXFrom.or h2 corollary_E_14
  have h4 : PolyTimeEFXFrom fun n m I U X =>
      (((InMainCaseA U X ∨ InMainCaseB U X) ∨ InMainCaseC U X) ∨ InMainCaseD U X) ∨
        InMainCaseE U X :=
    PolyTimeEFXFrom.or h3 lemma_F_1
  have h5 : PolyTimeEFXFrom fun n m I U X =>
      ((((InMainCaseA U X ∨ InMainCaseB U X) ∨ InMainCaseC U X) ∨ InMainCaseD U X) ∨
        InMainCaseE U X) ∨ InMainCaseF U X :=
    PolyTimeEFXFrom.or h4 lemma_G_10
  have h6 : PolyTimeEFXFrom fun n m I U X =>
      (((((InMainCaseA U X ∨ InMainCaseB U X) ∨ InMainCaseC U X) ∨ InMainCaseD U X) ∨
        InMainCaseE U X) ∨ InMainCaseF U X) ∨ InMainCaseG U X :=
    PolyTimeEFXFrom.or h5 lemma_H_3_poly
  have h : PolyTimeEFXFrom fun n m I U X =>
      ((((((InMainCaseA U X ∨ InMainCaseB U X) ∨ InMainCaseC U X) ∨ InMainCaseD U X) ∨
        InMainCaseE U X) ∨ InMainCaseF U X) ∨ InMainCaseG U X) ∨ InMainCaseH U X :=
    PolyTimeEFXFrom.or h6 lemma_8_2
  refine PolyTimeEFXFrom.mono h (fun n m I U X _ hS => ?_)
  have key : ∀ (S a b c d e f g : Prop), S →
      (((((((S ∧ a) ∨ (S ∧ ¬a ∧ b)) ∨ (S ∧ ¬a ∧ ¬b ∧ c)) ∨ (S ∧ ¬a ∧ ¬b ∧ ¬c ∧ d)) ∨
        (S ∧ ¬a ∧ ¬b ∧ ¬c ∧ ¬d ∧ e)) ∨ (S ∧ ¬a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e ∧ f)) ∨
        (S ∧ ¬a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e ∧ ¬f ∧ g)) ∨
        (S ∧ ¬a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e ∧ ¬f ∧ ¬g) := by
    intro S a b c d e f g hS
    by_cases ha : a
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨hS, ha⟩))))))
    by_cases hb : b
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨hS, ha, hb⟩))))))
    by_cases hc : c
    · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨hS, ha, hb, hc⟩)))))
    by_cases hd : d
    · exact .inl (.inl (.inl (.inl (.inr ⟨hS, ha, hb, hc, hd⟩))))
    by_cases he : e
    · exact .inl (.inl (.inl (.inr ⟨hS, ha, hb, hc, hd, he⟩)))
    by_cases hf : f
    · exact .inl (.inl (.inr ⟨hS, ha, hb, hc, hd, he, hf⟩))
    by_cases hg : g
    · exact .inl (.inr ⟨hS, ha, hb, hc, hd, he, hf, hg⟩)
    exact .inr ⟨hS, ha, hb, hc, hd, he, hf, hg⟩
  unfold InMainCaseA InMainCaseB InMainCaseC InMainCaseD InMainCaseE InMainCaseF
    InMainCaseG InMainCaseH
  exact key _ _ _ _ _ _ _ _ hS

end EFXMultigraph.Main

open EFXMultigraph in
theorem solution :
    (∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable → ∃ X : Alloc n m, IsCompleteEFX I.v X) ∧
    ∃ (A : ∀ n m : ℕ, Multigraph n m → OracleProg n m (Alloc n m)) (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable →
        IsCompleteEFX I.v ((A n m I.graph).eval I.v) ∧
          (A n m I.graph).queries I.v ≤ p.eval (n + m) := by
  obtain ⟨UB, pU, hUB⟩ := unitBundles_poly
  obtain ⟨A4, p4, hA4⟩ := alg4_poly
  obtain ⟨CP, pC, hCP⟩ := EFXMultigraph.Main.cases_poly
  have hpoly : ∃ (A : ∀ n m : ℕ, Multigraph n m → OracleProg n m (Alloc n m)) (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable →
        IsCompleteEFX I.v ((A n m I.graph).eval I.v) ∧
          (A n m I.graph).queries I.v ≤ p.eval (n + m) := by
    refine ⟨fun n m Γ => OracleProg.bind (UB n m Γ) (fun ab =>
      OracleProg.bind (A4 n m Γ ab.1 ab.2) (fun X => CP n m Γ ab.1 ab.2 X)), pU + p4 + pC, ?_⟩
    intro n m I hI
    obtain ⟨⟨U, hUa, hUb⟩, hcU⟩ := hUB n m I hI
    obtain ⟨hS, hc4⟩ := hA4 n m I U hI
    obtain ⟨hE, hcC⟩ := hCP n m I U _ hI hS
    rw [hUa, hUb] at hS hc4 hE hcC
    refine ⟨by simpa using hE, ?_⟩
    simp only [OracleProg.queries_bind, OracleProg.eval_bind, Polynomial.eval_add]
    omega
  refine ⟨fun n m I hI => ?_, hpoly⟩
  obtain ⟨A, p, hA⟩ := hpoly
  exact ⟨_, (hA n m I hI).1⟩
