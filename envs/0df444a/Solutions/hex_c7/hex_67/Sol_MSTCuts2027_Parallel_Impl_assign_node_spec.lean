-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.assign_node_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:18:15.520994+00:00
-- url     : https://prove2.me/submissions/b35819f7-23c3-4649-bdbc-5f2386949091

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants

open MSTCuts2027.Parallel Prog

private theorem branch_spec {n : ℕ} (P : Oracle ℝ n) (σ : Store ℝ) (vars : ℕ → ℤ)
    (S : Finset Loc) (ea eb : Expr) (x e a b : ℕ) (hσ : IsReady n σ)
    (hx : x < n) (he : e < n) (ha : a < n) (hb : b < n)
    (hv0 : vars 0 = x) (hv7 : vars 7 = e)
    (hea : ∀ τ : Store ℝ, τ.mem 0 = n → EvalTo (machine P) τ vars ea (a : ℤ) S)
    (heb : ∀ τ : Store ℝ, τ.mem 0 = n → EvalTo (machine P) τ vars eb (b : ℤ) S)
    (hS0 : Loc.word 0 ∈ S) (hS1 : Loc.word (tableAddr n a b) ∈ S)
    (hS2 : Loc.real (lamAddr n a b) ∈ S)
    (hne1 : tableAddr n x e ≠ tableAddr n a b) (hne2 : lamAddr n x e ≠ lamAddr n a b) :
    Spec (machine P) algorithms
      (block [.write (eTable (.var 0) (.var 7)) (.read (eTable ea eb)),
        .write (eTable (.var 7) (.var 0)) (.read (eTable ea eb)),
        .rcopy (eLam (.var 0) (.var 7)) (eLam ea eb),
        .rcopy (eLam (.var 7) (.var 0)) (eLam ea eb)]) σ vars
      (fun o => o.store = ⟨Function.update (Function.update σ.mem (tableAddr n x e)
            (σ.mem (tableAddr n a b))) (tableAddr n e x) (σ.mem (tableAddr n a b)),
          Function.update (Function.update σ.rmem (lamAddr n x e) (σ.rmem (lamAddr n a b)))
            (lamAddr n e x) (σ.rmem (lamAddr n a b))⟩ ∧ o.vars = vars ∧
        o.reads ⊆ S ∧
        o.writes = {Loc.word (tableAddr n x e), Loc.word (tableAddr n e x),
          Loc.real (lamAddr n x e), Loc.real (lamAddr n e x)} ∧
        o.work = 4 ∧ o.depth = 4) := by
  have hW : (n + 2) ^ 6 ≤ (machine P).wordMax := le_refl _
  have hWb : ∀ t, t ≤ 9 * (n + 1) ^ 4 → t ≤ (machine P).wordMax :=
    fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have hvx : ∀ τ : Store ℝ, EvalTo (machine P) τ vars (.var 0) (x : ℤ) S :=
    fun τ => evalTo_natVar hv0 (hWb _ (by nlinarith [hq]))
  have hve : ∀ τ : Store ℝ, EvalTo (machine P) τ vars (.var 7) (e : ℤ) S :=
    fun τ => evalTo_natVar hv7 (hWb _ (by nlinarith [hq]))
  have tabB : ∀ u v : ℕ, u < n → v < n → tableAddr n u v ≤ (machine P).wordMax := by
    intro u v hu hv; have := tableAddr_lt hu hv; exact hWb _ (by nlinarith [hq])
  have lamB : ∀ u v : ℕ, u < n → v < n → lamAddr n u v ≤ (machine P).wordMax := by
    intro u v hu hv; have := lamAddr_lt hu hv; exact hWb _ (by nlinarith [hq])
  have hneT0 : ∀ u v : ℕ, tableAddr n u v ≠ 0 := fun u v h => by
    have := one_le_tableAddr (n := n) u v; omega
  simp only [block]
  refine spec_seq ?_
  have h0 := hσ.1
  refine spec_write (k := tableAddr n x e)
    (evalTo_eTable h0 hS0 hW (hvx σ) (hve σ) hx.le he.le) (tabB _ _ hx he)
    (evalTo_read (evalTo_eTable h0 hS0 hW (hea σ h0) (heb σ h0) ha.le hb.le)
      (tabB _ _ ha hb) hS1 (hσ.2 _)) ?_
  intro r hr
  dsimp only
  set σ1 : Store ℝ := Store.mk (Function.update σ.mem (tableAddr n x e)
    (σ.mem (tableAddr n a b))) σ.rmem with hσ1
  have h01 : σ1.mem 0 = n := by
    simp only [σ1, Function.update_of_ne (hneT0 x e).symm]; exact h0
  have hσ1ab : σ1.mem (tableAddr n a b) = σ.mem (tableAddr n a b) := by
    simp only [σ1, Function.update_of_ne hne1.symm]
  refine spec_seq ?_
  refine spec_write (k := tableAddr n e x)
    (evalTo_eTable h01 hS0 hW (hve σ1) (hvx σ1) he.le hx.le) (tabB _ _ he hx)
    (evalTo_read (evalTo_eTable h01 hS0 hW (hea σ1 h01) (heb σ1 h01) ha.le hb.le)
      (tabB _ _ ha hb) hS1 (by rw [hσ1ab]; exact hσ.2 _)) ?_
  intro r2 hr2
  dsimp only
  set σ2 : Store ℝ := Store.mk (Function.update σ1.mem (tableAddr n e x)
    (σ1.mem (tableAddr n a b))) σ1.rmem with hσ2
  have h02 : σ2.mem 0 = n := by
    simp only [σ2, Function.update_of_ne (hneT0 e x).symm]; exact h01
  refine spec_seq ?_
  refine spec_rcopy (kd := lamAddr n x e) (ks := lamAddr n a b)
    (evalTo_eLam h02 hS0 hW (hvx σ2) (hve σ2) hx.le he.le)
    (evalTo_eLam h02 hS0 hW (hea σ2 h02) (heb σ2 h02) ha.le hb.le)
    (lamB _ _ hx he) (lamB _ _ ha hb) hS2 ?_
  intro r3 hr3
  dsimp only
  set σ3 : Store ℝ := Store.mk σ2.mem (Function.update σ2.rmem (lamAddr n x e)
    (σ2.rmem (lamAddr n a b))) with hσ3
  have h03 : σ3.mem 0 = n := h02
  refine spec_rcopy (kd := lamAddr n e x) (ks := lamAddr n a b)
    (evalTo_eLam h03 hS0 hW (hve σ3) (hvx σ3) he.le hx.le)
    (evalTo_eLam h03 hS0 hW (hea σ3 h03) (heb σ3 h03) ha.le hb.le)
    (lamB _ _ he hx) (lamB _ _ ha hb) hS2 ?_
  intro r4 hr4
  dsimp only
  refine ⟨?_, rfl, ?_, ?_, rfl, rfl⟩
  · have e3 : σ3.rmem (lamAddr n a b) = σ.rmem (lamAddr n a b) := by
      simp only [σ3, σ2, σ1, Function.update_of_ne hne2.symm]
    simp only [e3]
    simp only [σ3, σ2, σ1, Function.update_of_ne hne1.symm]
  · simp only [Finset.union_subset_iff]; exact ⟨hr, hr2, hr3, hr4⟩
  · ext t; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]


theorem solution : ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x l j i w e : ℕ),
    IsReady n σ → x < n → l < n → j + 1 < n → 2 * i + 1 < n → w < n → e < n →
    x ≠ w → x ≠ e → w ≠ e →
    σ.mem (treeAddr n x l (j + 1) i) = (w : ℤ) →
    ((σ.mem (treeAddr n x l j (2 * i)) = (w : ℤ) ∧ σ.mem (treeAddr n x l j (2 * i + 1)) = (e : ℤ)) ∨
     (σ.mem (treeAddr n x l j (2 * i)) = (e : ℤ) ∧ σ.mem (treeAddr n x l j (2 * i + 1)) = (w : ℤ))) →
    ∃ o, Halts (machine P) algorithms Prog.pAssignNode [(x : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] σ o ∧
      (σ.rmem (lamAddr n w e) ≤ σ.rmem (lamAddr n x w) →
        o.store = ⟨Function.update (Function.update σ.mem (tableAddr n x e) (σ.mem (tableAddr n w e)))
            (tableAddr n e x) (σ.mem (tableAddr n w e)),
          Function.update (Function.update σ.rmem (lamAddr n x e) (σ.rmem (lamAddr n w e)))
            (lamAddr n e x) (σ.rmem (lamAddr n w e))⟩) ∧
      (¬ σ.rmem (lamAddr n w e) ≤ σ.rmem (lamAddr n x w) →
        o.store = ⟨Function.update (Function.update σ.mem (tableAddr n x e) (σ.mem (tableAddr n x w)))
            (tableAddr n e x) (σ.mem (tableAddr n x w)),
          Function.update (Function.update σ.rmem (lamAddr n x e) (σ.rmem (lamAddr n x w)))
            (lamAddr n e x) (σ.rmem (lamAddr n x w))⟩) ∧
      o.reads ⊆ assignNodeReads n x l j i w e ∧ o.writes = assignNodeWrites n x e ∧
      o.work ≤ 20 ∧ o.depth ≤ 20 := by
  intro n P σ x l j i w e hσ hx hl hj hi hw he hxw hxe hwe hroot hch
  obtain ⟨u0, v0, hu0, hv0, hsum, hwle⟩ : ∃ u0 v0 : ℕ,
      σ.mem (treeAddr n x l j (2 * i)) = (u0 : ℤ) ∧
      σ.mem (treeAddr n x l j (2 * i + 1)) = (v0 : ℤ) ∧ u0 + v0 - w = e ∧ w ≤ u0 + v0 := by
    rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨w, e, h1, h2, by omega, by omega⟩
    · exact ⟨e, w, h1, h2, by omega, by omega⟩
  have hu0n : u0 < n := by
    rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> · rw [hu0] at h1; omega
  have hv0n : v0 < n := by
    rcases hch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> · rw [hv0] at h2; omega
  have hW : (n + 2) ^ 6 ≤ (machine P).wordMax := le_refl _
  have hWb : ∀ t, t ≤ 9 * (n + 1) ^ 4 → t ≤ (machine P).wordMax :=
    fun t ht => le_trans (pow6_bound ht) hW
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  have smallB : ∀ t, t ≤ 2 * n → t ≤ (machine P).wordMax := fun t ht => hWb _ (by nlinarith [hq])
  have h0 := hσ.1
  set S := assignNodeReads n x l j i w e with hS
  have hS0 : Loc.word 0 ∈ S := by simp [S, assignNodeReads]
  set vars0 := frame [(x : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] with hv
  apply spec_of_halts (body := assignNodeBody) rfl
  simp only [assignNodeBody, block]
  -- generic evaluation of register-based tree addresses
  have treeEv : ∀ (vs : ℕ → ℤ), vs 0 = x → vs 1 = l → vs 2 = j → vs 3 = i →
      ∀ (ej ei : Expr) (jj ii : ℕ), EvalTo (machine P) σ vs ej (jj : ℤ) S →
        EvalTo (machine P) σ vs ei (ii : ℤ) S → jj ≤ n → ii ≤ n →
        EvalTo (machine P) σ vs (eTree (.var 0) (.var 1) ej ei) (treeAddr n x l jj ii : ℤ) S := by
    intro vs h0' h1 h2 h3 ej ei jj ii hej hei hjj hii
    exact evalTo_eTree h0 hS0 hW (evalTo_natVar h0' (smallB _ (by omega)))
      (evalTo_natVar h1 (smallB _ (by omega))) hej hei hx.le hl.le hjj hii
  have treeB : ∀ jj ii, jj < n → ii < n → treeAddr n x l jj ii ≤ (machine P).wordMax := by
    intro jj ii hjj hii
    have := treeAddr_lt hx hl hjj hii
    unfold cutBase treeBase at this
    exact hWb _ (by nlinarith [hq])
  -- step 1
  refine spec_seq ?_
  have e2i : ∀ vs : ℕ → ℤ, vs 3 = i →
      EvalTo (machine P) σ vs ((2 : Expr) * .var 3) ((2 * i : ℕ) : ℤ) S := fun vs h3 =>
    evalTo_natMul (evalTo_natConst 2 (smallB _ (by omega))) (evalTo_natVar h3 (smallB _ (by omega)))
      (smallB _ (by omega))
  have e2i1 : ∀ vs : ℕ → ℤ, vs 3 = i →
      EvalTo (machine P) σ vs ((2 : Expr) * .var 3 + 1) ((2 * i + 1 : ℕ) : ℤ) S := fun vs h3 =>
    evalTo_natAdd (e2i vs h3) (evalTo_natConst 1 (smallB _ (by omega))) (smallB _ (by omega))
  have ej1 : ∀ vs : ℕ → ℤ, vs 2 = j →
      EvalTo (machine P) σ vs (.var 2 + 1) ((j + 1 : ℕ) : ℤ) S := fun vs h2 =>
    evalTo_natAdd (evalTo_natVar h2 (smallB _ (by omega))) (evalTo_natConst 1 (smallB _ (by omega)))
      (smallB _ (by omega))
  have evj : ∀ vs : ℕ → ℤ, vs 2 = j → EvalTo (machine P) σ vs (.var 2) (j : ℤ) S :=
    fun vs h2 => evalTo_natVar h2 (smallB _ (by omega))
  have evi : ∀ vs : ℕ → ℤ, vs 3 = i → EvalTo (machine P) σ vs (.var 3) (i : ℤ) S :=
    fun vs h3 => evalTo_natVar h3 (smallB _ (by omega))
  refine spec_setVar (x := (u0 : ℤ))
    (evalTo_natRead (treeEv vars0 rfl rfl rfl rfl _ _ j (2 * i) (evj vars0 rfl) (e2i vars0 rfl)
      (by omega) (by omega)) (treeB _ _ (by omega) (by omega)) (by simp [S, assignNodeReads])
      hu0 (smallB _ (by omega))) ?_
  intro r1 hr1
  dsimp only
  refine spec_seq ?_
  set vars1 := Function.update vars0 4 (u0 : ℤ)
  refine spec_setVar (x := (v0 : ℤ))
    (evalTo_natRead (treeEv vars1 rfl rfl rfl rfl _ _ j (2 * i + 1) (evj vars1 rfl)
      (e2i1 vars1 rfl) (by omega) (by omega)) (treeB _ _ (by omega) (by omega))
      (by simp [S, assignNodeReads]) hv0 (smallB _ (by omega))) ?_
  intro r2 hr2
  dsimp only
  refine spec_seq ?_
  set vars2 := Function.update vars1 5 (v0 : ℤ)
  refine spec_setVar (x := (w : ℤ))
    (evalTo_natRead (treeEv vars2 rfl rfl rfl rfl _ _ (j + 1) i (ej1 vars2 rfl)
      (evi vars2 rfl) (by omega) (by omega)) (treeB _ _ (by omega) (by omega))
      (by simp [S, assignNodeReads]) hroot (smallB _ (by omega))) ?_
  intro r3 hr3
  dsimp only
  refine spec_seq ?_
  set vars3 := Function.update vars2 6 (w : ℤ)
  have hsub : EvalTo (machine P) σ vars3 (.var 4 + .var 5 - .var 6) ((u0 + v0 - w : ℕ) : ℤ) S :=
    evalTo_natSub (evalTo_natAdd (evalTo_natVar (k := u0) rfl (smallB _ (by omega)))
      (evalTo_natVar (k := v0) rfl (smallB _ (by omega))) (smallB _ (by omega)))
      (evalTo_natVar (k := w) rfl (smallB _ (by omega))) hwle (smallB _ (by omega))
  rw [hsum] at hsub
  refine spec_setVar hsub ?_
  intro r4 hr4
  dsimp only
  set V := Function.update vars3 7 (e : ℤ) with hV
  have hV0 : V 0 = x := rfl
  have hV6 : V 6 = w := rfl
  have hV7 : V 7 = e := rfl
  have evw : ∀ τ : Store ℝ, EvalTo (machine P) τ V (.var 6) (w : ℤ) S :=
    fun τ => evalTo_natVar hV6 (smallB _ (by omega))
  have eve : ∀ τ : Store ℝ, EvalTo (machine P) τ V (.var 7) (e : ℤ) S :=
    fun τ => evalTo_natVar hV7 (smallB _ (by omega))
  have evx : ∀ τ : Store ℝ, EvalTo (machine P) τ V (.var 0) (x : ℤ) S :=
    fun τ => evalTo_natVar hV0 (smallB _ (by omega))
  have lamB : ∀ u v : ℕ, u < n → v < n → lamAddr n u v ≤ (machine P).wordMax := by
    intro u v hu hv; have := lamAddr_lt hu hv; exact hWb _ (by nlinarith [hq])
  have hc := evalTo_rle (evalTo_eLam h0 hS0 hW (evw σ) (eve σ) hw.le he.le)
    (evalTo_eLam h0 hS0 hW (evx σ) (evw σ) hx.le hw.le) (lamB _ _ hw he) (lamB _ _ hx hw)
    (by simp [S, assignNodeReads]) (by simp [S, assignNodeReads])
  refine spec_ite hc ?_
  have hneTab1 : tableAddr n x e ≠ tableAddr n w e := fun h =>
    hxw (tableAddr_inj (n := n) he he h).1
  have hneLam1 : lamAddr n x e ≠ lamAddr n w e := fun h =>
    hxw (lamAddr_inj (n := n) he he h).1
  have hneTab2 : tableAddr n x e ≠ tableAddr n x w := fun h =>
    hwe (tableAddr_inj (n := n) he hw h).2.symm
  have hneLam2 : lamAddr n x e ≠ lamAddr n x w := fun h =>
    hwe (lamAddr_inj (n := n) he hw h).2.symm
  have hwrites : ({Loc.word (tableAddr n x e), Loc.word (tableAddr n e x),
      Loc.real (lamAddr n x e), Loc.real (lamAddr n e x)} : Finset Loc) =
      assignNodeWrites n x e := rfl
  by_cases hcmp : σ.rmem (lamAddr n w e) ≤ σ.rmem (lamAddr n x w)
  · rw [if_pos (by simp [hcmp])]
    refine (branch_spec P σ V S (.var 6) (.var 7) x e w e hσ hx he hw he hV0 hV7
      (fun τ _ => evw τ) (fun τ _ => eve τ) hS0 (by simp [S, assignNodeReads])
      (by simp [S, assignNodeReads]) hneTab1 hneLam1).mono ?_
    rintro o ⟨hst, -, hrd, hwr, hwk, hdp⟩ r5 hr5
    refine ⟨fun _ => hst, fun h => absurd hcmp h, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.union_subset_iff]; exact ⟨hr1, hr2, hr3, hr4, hr5, hrd⟩
    · simp only [hwr, hwrites, Finset.empty_union]
    · simp only [hwk]; omega
    · simp only [hdp]; omega
  · rw [if_neg (by simp [hcmp])]
    refine (branch_spec P σ V S (.var 0) (.var 6) x e x w hσ hx he hx hw hV0 hV7
      (fun τ _ => evx τ) (fun τ _ => evw τ) hS0 (by simp [S, assignNodeReads])
      (by simp [S, assignNodeReads]) hneTab2 hneLam2).mono ?_
    rintro o ⟨hst, -, hrd, hwr, hwk, hdp⟩ r5 hr5
    refine ⟨fun h => absurd h hcmp, fun _ => hst, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.union_subset_iff]; exact ⟨hr1, hr2, hr3, hr4, hr5, hrd⟩
    · simp only [hwr, hwrites, Finset.empty_union]
    · simp only [hwk]; omega
    · simp only [hdp]; omega
