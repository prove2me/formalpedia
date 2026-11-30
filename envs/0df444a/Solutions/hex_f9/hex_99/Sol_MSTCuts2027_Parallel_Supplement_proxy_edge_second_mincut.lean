-- Prove2me | solution 1 for MSTCuts2027.Parallel.Supplement.proxy_edge_second_mincut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:19:40.828097+00:00
-- url     : https://prove2.me/submissions/9d018f8f-5fdc-40b2-9ad9-692d628f017d

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_a0.hex_58.Def_MSTCuts2027_Parallel_Supplement_SecondCutModel
import Definitions.hex_a9.hex_13.Def_MSTCuts2027_Parallel_Supplement_SecondAlgorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_9c.hex_89.Thm_MSTCuts2027_Parallel_Supplement_second_mincut_type1
import Theorems.hex_1c.hex_5f.Thm_MSTCuts2027_Parallel_Supplement_second_mincut_type2

open MSTCuts2027.Parallel MSTCuts2027.Parallel.Supplement

section aux
variable {V : Type} [Fintype V]

private theorem lam_le' (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v) :
    lam F u v ≤ F C :=
  csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, h, rfl⟩

private theorem lam_eq' (F : Finset V → ℝ) {u v : V} {C : Finset V} (hC : IsMincut F u v C) :
    lam F u v = F C := by
  apply le_antisymm (lam_le' F hC.1)
  apply le_csInf (s := F '' {D : Finset V | Separates D u v}) ⟨F C, C, hC.1, rfl⟩
  rintro y ⟨D, hD, rfl⟩
  exact hC.2 D hD

private theorem lam2_le' (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v)
    (h' : lam F u v < F C) : lam2 F u v ≤ F C :=
  csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, ⟨h, h'⟩, rfl⟩

private theorem exists_second [DecidableEq V] (F : Finset V → ℝ) {u v : V} {C : Finset V} (h : Separates C u v)
    (h' : lam F u v < F C) : ∃ D, IsSecondMincut F u v D ∧ F D = lam2 F u v := by
  classical
  have hs : ({D : Finset V | Separates D u v ∧ lam F u v < F D} : Set (Finset V)).Nonempty :=
    ⟨C, h, h'⟩
  obtain ⟨D, hD, hm⟩ := Set.exists_min_image _ F (Set.toFinite _) hs
  refine ⟨D, ⟨hD.1, hD.2, fun C' h1 h2 => hm C' ⟨h1, h2⟩⟩, ?_⟩
  apply le_antisymm
  · apply le_csInf (s := F '' {D : Finset V | Separates D u v ∧ lam F u v < F D}) ⟨F D, D, hD, rfl⟩
    rintro y ⟨D', hD', rfl⟩
    exact hm D' hD'
  · exact lam2_le' F hD.1 hD.2

private theorem sep_swap {D : Finset V} {x u v : V} (h1 : Separates D x v) (h2 : ¬ Separates D u v) :
    Separates D x u := by
  unfold Separates at *; tauto

private theorem sep_swap' {D : Finset V} {x u v : V} (h1 : Separates D x u) (h2 : ¬ Separates D u v) :
    Separates D x v := by
  unfold Separates at *; tauto

private theorem second_val [DecidableEq V] (F : Finset V → ℝ) {u v : V} {D : Finset V}
    (hD : IsSecondMincut F u v D) : F D = lam2 F u v := by
  apply le_antisymm _ (lam2_le' F hD.1 hD.2.1)
  apply le_csInf (s := F '' {C : Finset V | Separates C u v ∧ lam F u v < F C})
    ⟨F D, D, ⟨hD.1, hD.2.1⟩, rfl⟩
  rintro y ⟨C, hC, rfl⟩
  exact hD.2.2 C hC.1 hC.2

private theorem exists_second_of [DecidableEq V] (F : Finset V → ℝ) (hS : SecondMincutsExist F)
    {u v : V} (h : u ≠ v) : ∃ D, IsSecondMincut F u v D := by
  obtain ⟨C, h1, h2⟩ := hS u v h
  obtain ⟨D, hD, -⟩ := exists_second F h1 h2
  exact ⟨D, hD⟩

private theorem sep_ne {C : Finset V} {u v : V} (h : Separates C u v) : u ≠ v := by
  rintro rfl; unfold Separates at h; tauto

private theorem isMincut_swap [DecidableEq V] {F : Finset V → ℝ} {u v : V} {C : Finset V} (h : IsMincut F u v C) :
    IsMincut F v u C :=
  ⟨(separates_comm C u v).1 h.1, fun C' h' => h.2 C' ((separates_comm C' u v).2 h')⟩

private theorem isSecond_swap [DecidableEq V] {F : Finset V → ℝ} {u v : V} {C : Finset V}
    (h : IsSecondMincut F u v C) : IsSecondMincut F v u C :=
  ⟨(separates_comm C u v).1 h.1, by rw [lam_comm]; exact h.2.1,
    fun C' h1 h2 => h.2.2 C' ((separates_comm C' u v).2 h1) (by rw [lam_comm]; exact h2)⟩

private theorem side_swap {C : Finset V} {x u v : V} (h : Separates C u v) (hs : ¬ (x ∈ C ↔ u ∈ C)) :
    (x ∈ C ↔ v ∈ C) := by
  unfold Separates at h; tauto

end aux

private theorem core1 {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    (hF : IsSymmetricCutFunction F) (hS : SecondMincutsExist F) {u v x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (hlt : lam F x u < lam F u v) (heq : lam F x u = lam F x v)
    (C : Finset V) (hC : IsMincut F u v C) (hside : x ∈ C ↔ u ∈ C) :
    lam2 F x v ≤ lam2 F x u ∧ lam2 F x v ≤ lam2 F u v ∧
      (IsSecondMincut F x v C ∨ ∀ D, IsSecondMincut F x u D → IsSecondMincut F x v D) := by
  obtain ⟨Duv, hDuv⟩ := exists_second_of F hS (sep_ne hC.1)
  have hlam2uv : lam F u v < lam2 F u v := by rw [← second_val F hDuv]; exact hDuv.2.1
  obtain ⟨Dxu, hDxu⟩ := exists_second_of F hS hxu
  rcases second_mincut_type1 F hF u v x hxu hxv hlt heq C hC hside with
    ⟨⟨hA1, hA2⟩, -⟩ | ⟨⟨hB1, hB2⟩, -⟩
  · refine ⟨?_, by rw [hA1]; exact hlam2uv.le, Or.inl hA2⟩
    rw [← second_val F hDxu]
    by_cases hs : Separates Dxu u v
    · rw [hA1]; exact lam_le' F hs
    · exact lam2_le' F (sep_swap' hDxu.1 hs) (by rw [← heq]; exact hDxu.2.1)
  · have hDxv := (hB2 Dxu).2 hDxu
    exact ⟨le_of_eq ((second_val F hDxv).symm.trans (second_val F hDxu)),
      (hB1.trans hlam2uv).le, Or.inr fun D hD => (hB2 D).2 hD⟩

private theorem core2 {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    (hF : IsSymmetricCutFunction F) (hS : SecondMincutsExist F) {u v x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (h₁ : lam F u v = lam F x u) (h₂ : lam F x u = lam F x v)
    (C : Finset V) (hC : IsSecondMincut F u v C) (hside : x ∈ C ↔ u ∈ C) :
    lam2 F x v ≤ lam2 F x u ∧ lam2 F x v ≤ lam2 F u v ∧
      (IsSecondMincut F x v C ∨ ∀ D, IsSecondMincut F x u D → IsSecondMincut F x v D) := by
  obtain ⟨Dxu, hDxu⟩ := exists_second_of F hS hxu
  rcases second_mincut_type2 F hF u v x hxu hxv h₁ h₂ C hC hside with
    ⟨⟨hA1, hA2⟩, -⟩ | ⟨⟨hB1, hB2⟩, -⟩
  · refine ⟨?_, le_of_eq hA1, Or.inl hA2⟩
    rw [← second_val F hDxu]
    by_cases hs : Separates Dxu u v
    · rw [hA1]; exact lam2_le' F hs (by rw [h₁]; exact hDxu.2.1)
    · exact lam2_le' F (sep_swap' hDxu.1 hs) (by rw [← h₂]; exact hDxu.2.1)
  · have hDxv := (hB2 Dxu).2 hDxu
    exact ⟨le_of_eq ((second_val F hDxv).symm.trans (second_val F hDxu)),
      hB1.le, Or.inr fun D hD => (hB2 D).2 hD⟩

/-- `(x, a)` is a second-mincut proxy edge from `x` to `B` for the cover `Cov`. -/
private def Prox {V : Type} [Fintype V] (F : Finset V → ℝ) (x : V) (Cov : Set (Finset V))
    (B : Finset V) (a : V) : Prop :=
  a ∈ B ∧ ∀ w ∈ B, ((∃ D ∈ Cov, IsSecondMincut F x w D) ∨
    ∀ D, IsSecondMincut F x a D → IsSecondMincut F x w D) ∧ lam2 F x w ≤ lam2 F x a

private theorem prox_single {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ) (x : V)
    (Cov : Set (Finset V)) (a : V) : Prox F x Cov {a} a := by
  refine ⟨Finset.mem_singleton_self a, fun w hw => ?_⟩
  rw [Finset.mem_singleton] at hw
  subst hw
  exact ⟨Or.inr fun D hD => hD, le_refl _⟩

private theorem prox_insert {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ) (x : V)
    (Cov : Set (Finset V)) (B : Finset V) (a v s : V) (hP : Prox F x Cov B a)
    (hs : s = a ∨ s = v)
    (hstep : ∀ w, (w = a ∨ w = v) → ((∃ D ∈ Cov, IsSecondMincut F x w D) ∨
      ∀ D, IsSecondMincut F x s D → IsSecondMincut F x w D) ∧ lam2 F x w ≤ lam2 F x s) :
    Prox F x Cov (insert v B) s := by
  refine ⟨?_, fun w hw => ?_⟩
  · rcases hs with rfl | rfl
    · exact Finset.mem_insert_of_mem hP.1
    · exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 hw with rfl | hwB
  · exact hstep w (Or.inr rfl)
  obtain ⟨hcw, hlw⟩ := hP.2 w hwB
  obtain ⟨hca, hla⟩ := hstep a (Or.inl rfl)
  refine ⟨?_, hlw.trans hla⟩
  rcases hcw with h | h
  · exact Or.inl h
  · rcases hca with ⟨D, hD, hDa⟩ | h'
    · exact Or.inl ⟨D, hD, h D hDa⟩
    · exact Or.inr fun D hD => h D (h' D hD)

private theorem step_math {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    (hF : IsSymmetricCutFunction F) (hS : SecondMincutsExist F) {x a v : V}
    (hxa : x ≠ a) (hxv : x ≠ v) (hle : lam F x a ≤ lam F a v) (heq : lam F x a = lam F x v)
    (C1 C2 : Finset V) (hC1 : IsMincut F a v C1) (hC2 : IsSecondMincut F a v C2)
    (Cov : Set (Finset V)) (h1 : C1 ∈ Cov) (h2 : C2 ∈ Cov)
    (C : Finset V) (hC : C = if lam F a v ≤ lam F x a then C2 else C1)
    (s : V) (hs : s = if (x ∈ C ↔ a ∈ C) then a else v) :
    ∀ w, (w = a ∨ w = v) → ((∃ D ∈ Cov, IsSecondMincut F x w D) ∨
      ∀ D, IsSecondMincut F x s D → IsSecondMincut F x w D) ∧ lam2 F x w ≤ lam2 F x s := by
  -- generic conclusion from an elimination with eliminated `e` and survivor `t`
  have fin : ∀ (t e : V) (Ct : Finset V), Ct ∈ Cov → (t = a ∧ e = v ∨ t = v ∧ e = a) →
      lam2 F x e ≤ lam2 F x t →
      (IsSecondMincut F x e Ct ∨ ∀ D, IsSecondMincut F x t D → IsSecondMincut F x e D) →
      ∀ w, (w = a ∨ w = v) → ((∃ D ∈ Cov, IsSecondMincut F x w D) ∨
        ∀ D, IsSecondMincut F x t D → IsSecondMincut F x w D) ∧ lam2 F x w ≤ lam2 F x t := by
    intro t e Ct hCt hte hl hc w hw
    have : w = t ∨ w = e := by rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    rcases this with rfl | rfl
    · exact ⟨Or.inr fun D hD => hD, le_refl _⟩
    · refine ⟨?_, hl⟩
      rcases hc with h | h
      · exact Or.inl ⟨Ct, hCt, h⟩
      · exact Or.inr h
  by_cases ht : lam F a v ≤ lam F x a
  · have h₁ : lam F a v = lam F x a := le_antisymm ht hle
    rw [if_pos ht] at hC
    rw [hC] at hs
    by_cases hsd : (x ∈ C2 ↔ a ∈ C2)
    · rw [if_pos hsd] at hs
      subst hs
      obtain ⟨k1, -, k3⟩ := core2 F hF hS hxa hxv h₁ heq _ hC2 hsd
      exact fin s v C2 h2 (Or.inl ⟨rfl, rfl⟩) k1 k3
    · rw [if_neg hsd] at hs
      subst hs
      have h₁' : lam F s a = lam F x s := by rw [lam_comm, h₁, heq]
      obtain ⟨k1, -, k3⟩ := core2 F hF hS hxv hxa h₁' heq.symm _ (isSecond_swap hC2)
        (side_swap hC2.1 hsd)
      exact fin s a C2 h2 (Or.inr ⟨rfl, rfl⟩) k1 k3
  · have hlt : lam F x a < lam F a v := not_le.1 ht
    rw [if_neg ht] at hC
    rw [hC] at hs
    by_cases hsd : (x ∈ C1 ↔ a ∈ C1)
    · rw [if_pos hsd] at hs
      subst hs
      obtain ⟨k1, -, k3⟩ := core1 F hF hS hxa hxv hlt heq _ hC1 hsd
      exact fin s v C1 h1 (Or.inl ⟨rfl, rfl⟩) k1 k3
    · rw [if_neg hsd] at hs
      subst hs
      have hlt' : lam F x s < lam F s a := by rw [← heq, lam_comm F s a]; exact hlt
      obtain ⟨k1, -, k3⟩ := core1 F hF hS hxv hxa hlt' heq.symm _ (isMincut_swap hC1)
        (side_swap hC1.1 hsd)
      exact fin s a C1 h1 (Or.inr ⟨rfl, rfl⟩) k1 k3

namespace P10
open MSTCuts2027.Parallel.Prog

/-- The address expression of `M₂(u, v)`. -/
def eT2 (u v : Expr) : Expr := eRoundsBase + N * N + u * N + v

/-- Read `v = ord[l + i]` (register 6). -/
def st1 : Stmt := .setVar 6 (.read (eOrd (.var 1 + .var 2)))
/-- Type 2 (`λ(a,v) ≤ λ(x,a)`): pointer to the second mincut; Type 1: pointer to the mincut. -/
def st2 : Stmt :=
  .ite (.rle (eLam (.var 4) (.var 6)) (eLam (.var 0) (.var 4)))
    (.setVar 7 (.read (eT2 (.var 4) (.var 6))))
    (.setVar 7 (.read (eTable (.var 4) (.var 6))))
/-- Keep the candidate `a` if the tested cut keeps `x` on the side of `a`, else switch to `v`. -/
def st3 : Stmt :=
  .ite (.eq (.eq (.read (.var 7 + .var 0)) (.const 0)) (.eq (.read (.var 7 + .var 4)) (.const 0)))
    .skip (.setVar 4 (.var 6))
/-- Next iteration. -/
def st4 : Stmt := .call 0 [.var 0, .var 1, .var 2 + .const 1, .var 3, .var 4, .var 5]

/-- Procedure 0, registers `x, l, i, s, a, dest`: process positions `i, …, s - 1`, then write the
candidate to `dest`. -/
def loopBody : Stmt :=
  .ite (.lt (.var 2) (.var 3)) (.seq st1 (.seq st2 (.seq st3 st4))) (.write (.var 5) (.var 4))

/-- Procedure 1, arguments `x, l, s, dest`: start with the candidate `ord[l]`. -/
def entryBody : Stmt :=
  .call 0 [.var 0, .var 1, .const 1, .var 2, .read (eOrd (.var 1)), .var 3]

def progA : Program := [loopBody, entryBody]

def SS (n : ℕ) : Finset Loc :=
  (Finset.range (wordBound n + 1)).image Loc.word ∪ (Finset.range (wordBound n + 1)).image Loc.real

theorem ssw {n k : ℕ} (h : k ≤ wordBound n) : Loc.word k ∈ SS n :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)

theorem ssr {n k : ℕ} (h : k ≤ wordBound n) : Loc.real k ∈ SS n :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)

theorem bW {n t : ℕ} (h : t ≤ 9 * (n + 1) ^ 4) : t ≤ wordBound n := pow6_bound h

theorem sq_bound (n : ℕ) : n * n + 2 * n + 1 ≤ wordBound n := bW (by
  have h := Nat.pow_le_pow_right (show 1 ≤ n + 1 by omega) (show 2 ≤ 4 by norm_num)
  have : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  omega)

theorem cut2End_le (n : ℕ) : cut2End n ≤ wordBound n := by
  apply bW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  unfold cut2End cut2Base table2Base roundsBase cutBase treeBase
  nlinarith [hq]

theorem n_le (n : ℕ) : n ≤ wordBound n := by
  apply bW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  nlinarith [hq]

theorem evalTo_eT2 {n : ℕ} {P : Oracle ℝ n} {σ : Store ℝ} {vars : ℕ → ℤ} {S : Finset Loc}
    (h0 : σ.mem 0 = n) (hS : Loc.word 0 ∈ S) {eu ev : Expr} {u v : ℕ}
    (hu : EvalTo (machine P) σ vars eu (u : ℤ) S) (hv : EvalTo (machine P) σ vars ev (v : ℤ) S)
    (hu' : u ≤ n) (hv' : v ≤ n) :
    EvalTo (machine P) σ vars (eT2 eu ev) (table2Addr n u v : ℤ) S := by
  have hW : (n + 2) ^ 6 ≤ (machine P).wordMax := le_refl _
  have hN := evalTo_N h0 hS hW (vars := vars)
  have hb := evalTo_eRoundsBase h0 hS hW (vars := vars)
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have b1 : u * n ≤ n * n := Nat.mul_le_mul_right _ hu'
  have e1 := evalTo_natMul hN hN (bW (by nlinarith [hq]))
  have e2 := evalTo_natAdd hb e1 (bW (by unfold roundsBase cutBase treeBase; nlinarith [hq]))
  have e3 := evalTo_natMul hu hN (bW (by nlinarith [hq]))
  have e4 := evalTo_natAdd e2 e3 (bW (by unfold roundsBase cutBase treeBase; nlinarith [hq]))
  have e5 := evalTo_natAdd e4 hv (bW (by unfold roundsBase cutBase treeBase; nlinarith [hq]))
  exact e5

end P10

namespace P10
open MSTCuts2027.Parallel.Prog

theorem test_val (y z : ℤ) : ((if (if y = ((0:ℕ):ℤ) then (1:ℤ) else 0) =
    (if z = ((0:ℕ):ℤ) then 1 else 0) then (1:ℤ) else 0) ≠ 0) ↔ (y = 0 ↔ z = 0) := by
  by_cases h1 : y = 0 <;> by_cases h2 : z = 0 <;> simp [h1, h2]

theorem loop_spec {n : ℕ} (F : Finset (Fin n) → ℝ) (hF : IsSymmetricCutFunction F)
    (hS2 : SecondMincutsExist F) (P : Oracle ℝ n) (σ : Store ℝ) (l : ℕ) (L : List (Fin n))
    (x : Fin n) (dest : ℕ) (hσ : IsReady n σ) (hO : OrdOK σ l L) (hT : TableOK F σ L.toFinset)
    (hT2 : Table2OK F σ L.toFinset) (hR : LamRowOK F σ x L.toFinset) (hd : dest ≤ wordBound n)
    (hx : x ∉ L)
    (hL : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → lam F x u ≤ lam F u v ∧ lam F x u = lam F x v) :
    ∀ m i (a : Fin n), L.length - i = m → 1 ≤ i → i ≤ L.length →
      Prox F x (storedCover σ L.toFinset ∪ storedCover2 σ L.toFinset) (L.take i).toFinset a →
      Spec (machine P) progA loopBody σ
        (frame [((x : ℕ) : ℤ), (l : ℤ), (i : ℤ), (L.length : ℤ), ((a : ℕ) : ℤ), (dest : ℤ)])
        (fun o => o.work ≤ 7 * (L.length - i) + 2 ∧ ∃ a' : Fin n,
          o.store.mem dest = ((a' : ℕ) : ℤ) ∧
          Prox F x (storedCover σ L.toFinset ∪ storedCover2 σ L.toFinset) L.toFinset a') := by
  set Cov := storedCover σ L.toFinset ∪ storedCover2 σ L.toFinset with hCov
  have h0 : σ.mem 0 = n := hσ.1
  have hW : (n + 2) ^ 6 ≤ (machine P).wordMax := le_refl _
  have hS0 : Loc.word 0 ∈ SS n := ssw (Nat.zero_le _)
  have hn := n_le n
  have hlL := hO.2.1
  have ev : ∀ (vars : ℕ → ℤ) (i k : ℕ), vars i = (k : ℤ) → k ≤ wordBound n →
      EvalTo (machine P) σ vars (.var i) (k : ℤ) (SS n) := fun vars i k h hk => evalTo_natVar h hk
  have hrd : ∀ k, (σ.mem k).natAbs ≤ (machine P).wordMax := fun k => hσ.2 k
  intro m
  induction m with
  | zero =>
    intro i a hm hi1 hiL hP
    have hi : i = L.length := by omega
    subst hi
    unfold loopBody
    set vars0 : ℕ → ℤ := frame [((x : ℕ) : ℤ), (l : ℤ), (L.length : ℤ), (L.length : ℤ),
      ((a : ℕ) : ℤ), (dest : ℤ)] with hv0
    have c := evalTo_lt (ev vars0 2 L.length rfl (by omega)) (ev vars0 3 L.length rfl (by omega))
    refine spec_ite c ?_
    rw [if_neg (by simp)]
    refine spec_write (ev vars0 5 dest rfl hd) hd (ev vars0 4 a rfl (by omega)) ?_
    intro r _ r' _
    refine ⟨by simp, a, by simp, by rwa [List.take_length] at hP⟩
  | succ k ih =>
    intro i a hm hi1 hiL hP
    have hi : i < L.length := by omega
    have ha : a ∈ L := List.mem_of_mem_take (List.mem_toFinset.1 hP.1)
    have hvL : L[i] ∈ L := List.getElem_mem hi
    have htake : L.take (i + 1) = L.take i ++ [L[i]] := List.take_succ_eq_append_getElem hi
    have hav : a ≠ L[i] := by
      have hnd := hO.1.sublist (List.take_sublist (i + 1) L)
      rw [htake] at hnd
      exact (List.nodup_append.1 hnd).2.2 a (List.mem_toFinset.1 hP.1) _ (List.mem_singleton_self _)
    have hxa : x ≠ a := fun h => hx (h ▸ ha)
    have hxv : x ≠ L[i] := fun h => hx (h ▸ hvL)
    obtain ⟨hle, heq⟩ := hL a ha L[i] hvL hav
    have haF : a ∈ L.toFinset := List.mem_toFinset.2 ha
    have hvF : L[i] ∈ L.toFinset := List.mem_toFinset.2 hvL
    obtain ⟨p1, hp1m, hp1a, hp1b, hC1, hlam⟩ := hT a haF L[i] hvF hav
    obtain ⟨p2, hp2m, hp2a, hp2b, hC2⟩ := hT2 a haF L[i] hvF hav
    have hlx := hR a haF
    have hrb : roundsBase n ≤ wordBound n := le_trans (by unfold cut2End cut2Base table2Base; omega)
      (cut2End_le n)
    have hc2 := cut2End_le n
    -- the mathematical step
    have hnext : ∀ p : ℕ, (p = if lam F a L[i] ≤ lam F x a then p2 else p1) →
        Prox F x Cov (L.take (i + 1)).toFinset
          (if (σ.mem (p + x) = 0 ↔ σ.mem (p + a) = 0) then a else L[i]) := by
      intro p hp
      have hset : (L.take (i + 1)).toFinset = insert L[i] (L.take i).toFinset := by
        ext w
        simp only [List.mem_toFinset, Finset.mem_insert, htake, List.mem_append,
          List.mem_singleton]
        tauto
      rw [hset]
      refine prox_insert F x Cov _ a L[i] _ hP (by split; exacts [Or.inl rfl, Or.inr rfl]) ?_
      refine step_math F hF hS2 hxa hxv hle heq _ _ hC1 hC2 Cov
        (Or.inl ⟨a, haF, L[i], hvF, hav, p1, hp1m, rfl⟩)
        (Or.inr ⟨a, haF, L[i], hvF, hav, p2, hp2m, rfl⟩) (cutAt n σ.mem p)
        (by rw [hp]; exact apply_ite _ _ _ _) _ ?_
      have : (σ.mem (p + x) = 0 ↔ σ.mem (p + a) = 0) ↔
          (x ∈ cutAt n σ.mem p ↔ a ∈ cutAt n σ.mem p) := by
        simp only [mem_cutAt]
        exact ⟨fun h => not_iff_not.2 h, fun h => not_iff_not.1 h⟩
      simp only [this]
    have hxn := x.isLt
    have han := a.isLt
    have hvn := (L[i]).isLt
    set vars0 : ℕ → ℤ := frame [((x : ℕ) : ℤ), (l : ℤ), (i : ℤ), (L.length : ℤ),
      ((a : ℕ) : ℤ), (dest : ℤ)] with hv0
    -- the recursive call
    have hcall : ∀ (b : Fin n) (vars : ℕ → ℤ), vars 0 = ((x : ℕ) : ℤ) → vars 1 = (l : ℤ) →
        vars 2 = (i : ℤ) → vars 3 = (L.length : ℤ) → vars 4 = ((b : ℕ) : ℤ) →
        vars 5 = (dest : ℤ) → Prox F x Cov (L.take (i + 1)).toFinset b →
        Spec (machine P) progA st4 σ vars (fun o => o.work ≤ 7 * (L.length - (i + 1)) + 3 ∧
          ∃ a' : Fin n, o.store.mem dest = ((a' : ℕ) : ℤ) ∧ Prox F x Cov L.toFinset a') := by
      intro b vars e0 e1 e2 e3 e4 e5 hb
      have hbn := b.isLt
      unfold st4
      have a2 : EvalTo (machine P) σ vars (.var 2 + .const 1) ((i + 1 : ℕ) : ℤ) (SS n) :=
        evalTo_natAdd (ev vars 2 i e2 (by omega)) (evalTo_natConst 1 (by show 1 ≤ wordBound n; omega))
          (by show i + 1 ≤ wordBound n; omega)
      refine spec_call (evalListTo_cons (ev vars 0 x e0 (by omega))
        (evalListTo_cons (ev vars 1 l e1 (by omega)) (evalListTo_cons a2
        (evalListTo_cons (ev vars 3 L.length e3 (by omega))
        (evalListTo_cons (ev vars 4 b e4 (by omega))
        (evalListTo_cons (ev vars 5 dest e5 hd) evalListTo_nil)))))) rfl ?_
      refine Spec.mono (ih (i + 1) b (by omega) (by omega) (by omega) hb) ?_
      rintro o ⟨hw, a', h1, h2⟩ r _
      exact ⟨by simp only; omega, a', h1, h2⟩
    -- the candidate update, for the pointer `p` of the tested cut
    have hrest : ∀ p : ℕ, p + n ≤ wordBound n →
        Prox F x Cov (L.take (i + 1)).toFinset
          (if (σ.mem (p + x) = 0 ↔ σ.mem (p + a) = 0) then a else L[i]) →
        Spec (machine P) progA (.seq st3 st4) σ
          (Function.update (Function.update vars0 6 ((L[i] : ℕ) : ℤ)) 7 (p : ℤ))
          (fun o => o.work ≤ 7 * (L.length - (i + 1)) + 5 ∧
            ∃ a' : Fin n, o.store.mem dest = ((a' : ℕ) : ℤ) ∧ Prox F x Cov L.toFinset a') := by
      intro p hpb hprox
      set vars2 := Function.update (Function.update vars0 6 ((L[i] : ℕ) : ℤ)) 7 (p : ℤ) with hv2
      have g0 : vars2 0 = ((x : ℕ) : ℤ) := rfl
      have g1 : vars2 1 = (l : ℤ) := rfl
      have g2 : vars2 2 = (i : ℤ) := rfl
      have g3 : vars2 3 = (L.length : ℤ) := rfl
      have g4 : vars2 4 = ((a : ℕ) : ℤ) := rfl
      have g5 : vars2 5 = (dest : ℤ) := rfl
      have g6 : vars2 6 = ((L[i] : ℕ) : ℤ) := rfl
      have g7 : vars2 7 = (p : ℤ) := rfl
      refine spec_seq ?_
      unfold st3
      have r1 := evalTo_read (evalTo_natAdd (ev vars2 7 p g7 (by omega)) (ev vars2 0 x g0 (by omega))
        (by show p + x ≤ wordBound n; omega)) (by show p + x ≤ wordBound n; omega)
        (ssw (by omega)) (hrd _)
      have r2 := evalTo_read (evalTo_natAdd (ev vars2 7 p g7 (by omega)) (ev vars2 4 a g4 (by omega))
        (by show p + a ≤ wordBound n; omega)) (by show p + a ≤ wordBound n; omega)
        (ssw (by omega)) (hrd _)
      have z := evalTo_natConst (M := machine P) (σ := σ) (vars := vars2) (S := SS n) 0
        (Nat.zero_le _)
      refine spec_ite (evalTo_eq (evalTo_eq r1 z) (evalTo_eq r2 z)) ?_
      by_cases hc : (σ.mem (p + x) = 0 ↔ σ.mem (p + a) = 0)
      · rw [if_pos ((test_val _ _).2 hc)]
        refine spec_skip ?_
        intro r _
        rw [if_pos hc] at hprox
        refine Spec.mono (hcall a vars2 g0 g1 g2 g3 g4 g5 hprox) ?_
        rintro o ⟨hw, h⟩
        exact ⟨by simp only; omega, h⟩
      · rw [if_neg (fun h => hc ((test_val _ _).1 h))]
        refine spec_setVar (ev vars2 6 (L[i] : ℕ) g6 (by omega)) ?_
        intro r _ r' _
        rw [if_neg hc] at hprox
        refine Spec.mono (hcall L[i] (Function.update vars2 4 ((L[i] : ℕ) : ℤ)) rfl rfl rfl rfl rfl
          rfl hprox) ?_
        rintro o ⟨hw, h⟩
        exact ⟨by simp only; omega, h⟩
    -- the iteration
    have hsq := sq_bound n
    have hmn : ∀ u v : ℕ, u < n → v < n → u * n + v < n * n := by
      intro u v hu hv
      have h1 : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
      have : (u + 1) * n = u * n + n := by ring
      omega
    unfold loopBody
    refine spec_ite (evalTo_lt (ev vars0 2 i rfl (by omega)) (ev vars0 3 L.length rfl (by omega))) ?_
    rw [if_pos (by simp [hi])]
    refine spec_seq ?_
    unfold st1
    have hli : EvalTo (machine P) σ vars0 (.var 1 + .var 2) ((l + i : ℕ) : ℤ) (SS n) :=
      evalTo_natAdd (ev vars0 1 l rfl (by omega)) (ev vars0 2 i rfl (by omega))
        (by show l + i ≤ wordBound n; omega)
    have hob : ordAddr n (l + i) ≤ wordBound n := by unfold ordAddr; omega
    refine spec_setVar (evalTo_natRead (evalTo_eOrd h0 hS0 hW hli (by omega)) hob (ssw hob)
      (hO.2.2 i hi) (by show (L[i] : ℕ) ≤ wordBound n; omega)) ?_
    intro r1 _
    refine spec_seq ?_
    unfold st2
    set vars1 := Function.update vars0 6 ((L[i] : ℕ) : ℤ) with hv1
    have q0 : vars1 0 = ((x : ℕ) : ℤ) := rfl
    have q4 : vars1 4 = ((a : ℕ) : ℤ) := rfl
    have q6 : vars1 6 = ((L[i] : ℕ) : ℤ) := rfl
    have ea := ev vars1 4 a q4 (by omega)
    have ex := ev vars1 0 x q0 (by omega)
    have evv := ev vars1 6 (L[i] : ℕ) q6 (by omega)
    have hl1 : lamAddr n a L[i] ≤ wordBound n := by
      have := hmn a L[i] han hvn; unfold lamAddr; omega
    have hl2 : lamAddr n x a ≤ wordBound n := by
      have := hmn x a hxn han; unfold lamAddr; omega
    refine spec_ite (evalTo_rle (evalTo_eLam h0 hS0 hW ea evv (by omega) (by omega))
      (evalTo_eLam h0 hS0 hW ex ea (by omega) (by omega)) hl1 hl2 (ssr hl1) (ssr hl2)) ?_
    have hcl : (σ.rmem (lamAddr n a L[i]) ≤ σ.rmem (lamAddr n x a)) ↔
        lam F a L[i] ≤ lam F x a := by rw [hlam, hlx]
    by_cases hc : σ.rmem (lamAddr n a L[i]) ≤ σ.rmem (lamAddr n x a)
    · rw [if_pos (by simp [hc])]
      have ht2 : table2Addr n a L[i] ≤ wordBound n := by
        have h1 := hmn a L[i] han hvn
        have h2 := cut2End_le n
        unfold cut2End cut2Base at h2; unfold table2Addr; omega
      have hp2w : p2 + n ≤ wordBound n := le_trans hp2b (cut2End_le n)
      refine spec_setVar (evalTo_natRead (evalTo_eT2 h0 hS0 ea evv (by omega) (by omega)) ht2
        (ssw ht2) hp2m (by show p2 ≤ wordBound n; omega)) ?_
      intro r2 _ r2' _
      refine Spec.mono (hrest p2 hp2w (hnext p2 (by rw [if_pos (hcl.1 hc)]))) ?_
      rintro o ⟨hw, h⟩ r3 _
      exact ⟨by simp only; omega, h⟩
    · rw [if_neg (by simp [hc])]
      have ht1 : tableAddr n a L[i] ≤ wordBound n := by
        have := tableAddr_lt (n := n) a.isLt (L[i]).isLt
        omega
      have hp1w : p1 + n ≤ wordBound n := le_trans hp1b hrb
      refine spec_setVar (evalTo_natRead (evalTo_eTable h0 hS0 hW ea evv (by omega) (by omega)) ht1
        (ssw ht1) hp1m (by show p1 ≤ wordBound n; omega)) ?_
      intro r2 _ r2' _
      refine Spec.mono (hrest p1 hp1w (hnext p1 (by rw [if_neg (fun h => hc (hcl.2 h))]))) ?_
      rintro o ⟨hw, h⟩ r3 _
      exact ⟨by simp only; omega, h⟩
end P10


open MSTCuts2027.Parallel.Prog in
theorem solution :
    ∃ (A : Program) (entry c k : ℕ), ∀ (n : ℕ) (F : Finset (Fin n) → ℝ),
      IsSymmetricCutFunction F → SecondMincutsExist F →
      ∀ (P : Oracle ℝ n) (σ : Store ℝ) (l : ℕ) (L : List (Fin n)) (x : Fin n) (dest : ℕ)
        (T₂ : SimpleGraph {y // y ∈ L.toFinset}),
        IsReady n σ → OrdOK σ l L → TableOK F σ L.toFinset → Table2OK F σ L.toFinset →
        LamRowOK F σ x L.toFinset → dest ≤ wordBound n →
        IsMST2On F L.toFinset T₂ → x ∉ L →
        (∀ u ∈ L, ∀ v ∈ L, u ≠ v → lam F x u ≤ lam F u v ∧ lam F x u = lam F x v) →
        ∃ o : Outcome ℝ,
          Halts (⟨(n + 2) ^ k, P⟩ : Machine ℝ n) A entry
            [((x : ℕ) : ℤ), (l : ℤ), (L.length : ℤ), (dest : ℤ)] σ o ∧
          o.work ≤ c * L.length ∧
          ∃ a : Fin n, o.store.mem dest = ((a : ℕ) : ℤ) ∧
            IsProxyEdge2 F x L.toFinset
              (storedCover σ L.toFinset ∪ storedCover2 σ L.toFinset) a := by
  refine ⟨P10.progA, 1, 10, 6, ?_⟩
  intro n F hF hS2 P σ l L x dest T₂ hσ hO hT hT2 hR hd hMST hx hL
  have hne : L ≠ [] := by
    rintro rfl
    obtain ⟨⟨y, hy⟩⟩ := hMST.1.2.connected.nonempty
    simp at hy
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  have h0 : σ.mem 0 = n := hσ.1
  have hW : (n + 2) ^ 6 ≤ (machine P).wordMax := le_refl _
  have hS0 : Loc.word 0 ∈ P10.SS n := P10.ssw (Nat.zero_le _)
  have hn := P10.n_le n
  have hsq := P10.sq_bound n
  have hlL := hO.2.1
  have hx0 := (L[0]).isLt
  have hxn := x.isLt
  have ev : ∀ (vars : ℕ → ℤ) (i k : ℕ), vars i = (k : ℤ) → k ≤ wordBound n →
      EvalTo (machine P) σ vars (.var i) (k : ℤ) (P10.SS n) := fun vars i k h hk => evalTo_natVar h hk
  have key : ∃ o, Halts (machine P) P10.progA 1
      [((x : ℕ) : ℤ), (l : ℤ), (L.length : ℤ), (dest : ℤ)] σ o ∧
      (o.work ≤ 10 * L.length ∧ ∃ a : Fin n, o.store.mem dest = ((a : ℕ) : ℤ) ∧
        Prox F x (storedCover σ L.toFinset ∪ storedCover2 σ L.toFinset) L.toFinset a) := by
    apply spec_of_halts (body := P10.entryBody) rfl
    unfold P10.entryBody
    set vars0 : ℕ → ℤ := frame [((x : ℕ) : ℤ), (l : ℤ), (L.length : ℤ), (dest : ℤ)] with hv0
    have hob : ordAddr n l ≤ wordBound n := by unfold ordAddr; omega
    have hm : σ.mem (ordAddr n l) = ((L[0] : Fin n) : ℕ) := by simpa using hO.2.2 0 hpos
    have rd := evalTo_natRead (evalTo_eOrd h0 hS0 hW (ev vars0 1 l rfl (by omega)) (by omega))
      hob (P10.ssw hob) hm (by show ((L[0] : Fin n) : ℕ) ≤ wordBound n; omega)
    refine spec_call (evalListTo_cons (ev vars0 0 x rfl (by omega))
      (evalListTo_cons (ev vars0 1 l rfl (by omega))
      (evalListTo_cons (evalTo_natConst 1 (by show 1 ≤ wordBound n; omega))
      (evalListTo_cons (ev vars0 2 L.length rfl (by omega))
      (evalListTo_cons rd
      (evalListTo_cons (ev vars0 3 dest rfl hd) evalListTo_nil)))))) rfl ?_
    have hp1 : Prox F x (storedCover σ L.toFinset ∪ storedCover2 σ L.toFinset)
        (L.take 1).toFinset L[0] := by
      have : L.take 1 = [L[0]] := by
        cases L with
        | nil => exact absurd rfl hne
        | cons y t => simp
      rw [this, show ([L[0]] : List (Fin n)).toFinset = {L[0]} by simp]
      exact prox_single F x _ _
    refine Spec.mono (P10.loop_spec F hF hS2 P σ l L x dest hσ hO hT hT2 hR hd hx hL
      (L.length - 1) 1 L[0] rfl (le_refl _) hpos hp1) ?_
    rintro o ⟨hw, a', h1, h2⟩ r _
    exact ⟨by simp only; omega, a', h1, h2⟩
  obtain ⟨o, ho, hw, a, h1, h2⟩ := key
  exact ⟨o, ho, hw, a, h1, h2.1, fun w hw => (h2.2 w hw).1, fun w hw => (h2.2 w hw).2⟩
