-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:40:31.514924+00:00
-- url     : https://prove2.me/submissions/fdd53773-d7da-4a60-bb2d-55c1a1a8315a

import Mathlib
import Definitions.hex_49.hex_ba.Def_SingleSampleCombPI_XOS_Supplement_GreedyDR

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

namespace CubeProof

private abbrev Bit := ZMod 2
private abbrev Node (m : ℕ) := Fin m → ℕ
private abbrev Form (m : ℕ) := Finset (Fin m) → Node m → Bit

private lemma twiceZero (x : Bit) : x+x = 0 := by
  rw [← two_mul, show (2:Bit) = 0 by decide, zero_mul]

private def advance {m : ℕ} (v : Node m) (i : Fin m) : Node m :=
  fun j => v j + if j = i then 1 else 0

private lemma commute {m : ℕ} (v : Node m) (i j : Fin m) :
    advance (advance v i) j = advance (advance v j) i := by
  funext k; unfold advance; omega

private def cob {m : ℕ} (F : Form m) : Form m := fun I v =>
  ∑ i ∈ I, (F (I.erase i) (advance v i) - F (I.erase i) v)

private lemma closed {m : ℕ} (F : Form m) (I : Finset (Fin m)) (v : Node m) :
    cob (cob F) I v = 0 := by
  let D := fun (i j : Fin m) =>
    let J := (I.erase i).erase j
    (F J (advance (advance v i) j) - F J (advance v i)) - (F J (advance v j) - F J v)
  let term := fun p : Fin m × Fin m => if p.2 = p.1 then 0 else D p.1 p.2
  have he : cob (cob F) I v = ∑ p ∈ I ×ˢ I, term p := by
    rw [Finset.sum_product]
    unfold cob
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add I (fun j => term (i,j)) hi]
    simp only [term, if_true, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_neg (Finset.mem_erase.mp hj).1]
  rw [he]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    have eq : term (i,j) = term (j,i) := by
      by_cases h : j = i
      · subst j; rfl
      · simp only [term, D, h, Ne.symm h, if_false]
        rw [Finset.erase_right_comm, commute]
        abel
    rw [Prod.swap_prod_mk, eq, twiceZero]
  · rintro ⟨i,j⟩ _ hn heq
    have h : j = i := congrArg Prod.fst heq
    exact hn (if_pos h)
  · intro p hp
    exact Finset.mem_product.mpr (Finset.mem_product.mp hp).symm
  · intro p _; rfl

private def degree {m : ℕ} (f : Fin m → Node m → Bit) : List (Fin m) → Form m
  | [] => fun _ _ => 1
  | i::L => cob (fun I v => f i v * degree f L I v)

private lemma degreeClosed {m : ℕ} (f : Fin m → Node m → Bit) (L : List (Fin m))
    (I : Finset (Fin m)) (v : Node m) : cob (degree f L) I v = 0 := by
  cases L with
  | nil => simp [cob, degree]
  | cons i L => exact closed _ _ _

private def cell {m : ℕ} (I : Finset (Fin m)) (v u : Node m) : Prop :=
  ∀ j, v j ≤ u j ∧ u j ≤ v j + if j ∈ I then 1 else 0

private lemma cellSelf {m : ℕ} (I : Finset (Fin m)) (v : Node m) : cell I v v :=
  fun _ => ⟨le_rfl, Nat.le_add_right _ _⟩

private lemma cellStep {m : ℕ} {I : Finset (Fin m)} {i : Fin m} (hi : i ∈ I) (v : Node m) :
    cell I v (advance v i) := by
  intro j
  unfold advance
  by_cases h : j=i <;> simp [h, hi]

private lemma constantZero {m : ℕ} (f : Fin m → Node m → Bit) (L : List (Fin m))
    (I : Finset (Fin m)) (v : Node m) (i : Fin m) (hi : i ∈ L) (a : Bit)
    (hc : ∀ u, cell I v u → f i u = a) : degree f L I v = 0 := by
  induction L generalizing I v with
  | nil => contradiction
  | cons k L ih =>
    rcases List.mem_cons.mp hi with h|h
    · subst k
      calc
        _ = a * cob (degree f L) I v := by
          rw [degree]
          unfold cob
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only
          rw [hc _ (cellStep hj v), hc _ (cellSelf _ _), mul_sub]
        _ = 0 := by rw [degreeClosed, mul_zero]
    · rw [degree]
      apply Finset.sum_eq_zero
      intro j hj
      have sub (u) (hu : cell (I.erase j) v u) : cell I v u := by
        intro k
        have hk := hu k
        simp only [Finset.mem_erase] at hk
        split_ifs at * <;> grind
      have sub' (u) (hu : cell (I.erase j) (advance v j) u) : cell I v u := by
        intro k
        have hk := hu k
        simp only [Finset.mem_erase, advance] at hk
        by_cases e : k=j
        · subst k; simpa [hj] using (show v j ≤ u j ∧ u j ≤ v j + 1 by simp at hk; omega)
        · simp [e] at hk; exact hk
      dsimp only
      rw [ih _ _ h (fun u hu => hc u (sub' u hu)), ih _ _ h (fun u hu => hc u (sub u hu))]
      simp

private abbrev Grid (m N : ℕ) := Fin m → Fin N

private def exchange {m N : ℕ} (i : Fin m) : Equiv.Perm (Grid m N × Fin N) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private def baseNode {m N : ℕ} (I : Finset (Fin m)) (z : Grid m N) : Node m :=
  fun j => if j ∈ I then (z j).val else N

private lemma sumFace {m N : ℕ} (hN : (N:Bit) = 1) (I : Finset (Fin m)) (i : Fin m) (hi : i ∈ I)
    (F : Node m → Bit) :
    (∑ z : Grid m N, (F (advance (baseNode I z) i) - F (baseNode I z))) =
    ∑ z : Grid m N, (F (baseNode (I.erase i) z) - F (Function.update (baseNode (I.erase i) z) i 0)) := by
  let g := fun z : Grid m N => F (advance (baseNode I z) i) - F (baseNode I z)
  have eq : (∑ z, g z) = ∑ z, ∑ t : Fin N, g (Function.update z i t) := by
    have h := Equiv.sum_comp (exchange (N := N) i) (fun p => g p.1)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simpa only [exchange, Equiv.coe_fn_mk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hN, one_mul] using h.symm
  refine eq.trans (Finset.sum_congr rfl fun z _ => ?_)
  let y := baseNode (I.erase i) z
  let f := fun k : ℕ => F (Function.update y i k)
  have h1 (t : Fin N) : baseNode I (Function.update z i t) = Function.update y i t.val := by
    funext j
    by_cases h : j=i <;> simp [h, baseNode, hi, y]
  have h2 (t : Fin N) : advance (baseNode I (Function.update z i t)) i =
      Function.update y i (t.val + 1) := by
    rw [h1]; funext j; by_cases h : j=i <;> simp [advance, h]
  have he : Function.update y i N = y := by
    funext j; by_cases h : j=i <;> simp [h, y, baseNode]
  calc
    _ = ∑ t : Fin N, (f (t.val+1) - f t.val) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold g f
      rw [h2, h1]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1) - f k), Finset.sum_range_sub]
      unfold f; rw [he]

private lemma degreeSum {m N : ℕ} (hN : (N:Bit) = 1) (f : Fin m → Node m → Bit)
    (hl : ∀ i v, v i = 0 → f i v = 0) (hh : ∀ i v, v i = N → f i v = 1)
    (L : List (Fin m)) (hd : L.Nodup) :
    (∑ z : Grid m N, degree f L L.toFinset (baseNode L.toFinset z)) = 1 := by
  induction L with
  | nil => simp [degree, Fintype.card_fun, hN]
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hd
    let I := (i::L).toFinset
    let F := fun k v => f i v * degree f L (I.erase k) v
    have him : i ∈ I := by simp [I]
    have hi' : I.erase i = L.toFinset := by simp [I, hi]
    change (∑ z : Grid m N, ∑ k ∈ I, (F k (advance (baseNode I z) k) - F k (baseNode I z))) = 1
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i him]
    · rw [sumFace hN I i him (F i)]
      refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (ih hL)
      unfold F
      rw [hh i _ (by simp [baseNode]), hl i _ (by simp), hi', one_mul, zero_mul, sub_zero]
    · intro k hk hki
      have hkL : k ∈ L := (List.mem_cons.mp (List.mem_toFinset.mp hk)).resolve_left hki
      rw [sumFace hN I k hk (F k)]
      apply Finset.sum_eq_zero
      intro z _
      have face (v : Node m) (a : Bit) (h : ∀ u : Node m, u k = v k → f k u = a) : F k v = 0 := by
        unfold F
        rw [constantZero f L _ _ k hkL a, mul_zero]
        intro u hu
        apply h
        have e := hu k
        simp at e
        omega
      rw [face _ 1 (fun u hu => hh k u (by simpa [baseNode] using hu)),
        face _ 0 (fun u hu => hl k u (by simpa using hu)), sub_self]

private def box (m : ℕ) : Set (Vec m) := {x | InDom .divisible x}

private lemma boxCompact (m : ℕ) : IsCompact (box m) := by
  have eq : box m = Set.Icc 0 1 := by
    ext x
    exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩, fun h j => ⟨h.1 j, h.2 j⟩⟩
  rw [eq]; exact isCompact_Icc

private noncomputable def atNode {m : ℕ} (N : ℕ) (v : Node m) : Vec m := fun i => v i / (N:ℝ)

private lemma approx {m : ℕ} (T : Vec m → Vec m) (hT : Set.MapsTo T (box m) (box m))
    (hc : ContinuousOn T (box m)) (ε : ℝ) (he : 0 < ε) :
    ∃ x ∈ box m, ‖T x - x‖ < ε := by
  let g := fun x => T x - x
  have hg : ContinuousOn g (box m) := hc.sub continuousOn_id
  obtain ⟨δ, hd, hdg⟩ := Metric.uniformContinuousOn_iff.mp
    ((boxCompact m).uniformContinuousOn_of_continuous hg) ε he
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd
  let N := 2*k+1
  have hn : 0 < N := Nat.succ_pos _
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hn2 : (N:Bit) = 1 := by unfold N; push_cast; rw [show (2:Bit) = 0 by decide, zero_mul, zero_add]
  have mesh : 1 / (N:ℝ) < δ := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by unfold N; push_cast; linarith)) hk
  let f := fun (i : Fin m) (v : Node m) =>
    if v i = 0 then (0:Bit) else if v i = N ∨ g (atNode N v) i ≤ 0 then 1 else 0
  have low (i v) (h : v i = 0) : f i v = 0 := if_pos h
  have high (i v) (h : v i = N) : f i v = 1 := by simp [f, h, hn.ne']
  have nonzero : (∑ z : Grid m N, degree f Finset.univ.toList Finset.univ (baseNode Finset.univ z)) ≠ 0 := by
    have h := degreeSum hn2 f low high Finset.univ.toList (Finset.nodup_toList _)
    rw [Finset.toList_toFinset] at h
    exact h.trans_ne one_ne_zero
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  let v := baseNode Finset.univ z
  have hcell (u : Node m) (hu : cell Finset.univ v u) (i : Fin m) :
      v i ≤ u i ∧ u i ≤ v i + 1 ∧ u i ≤ N := by
    have hu' := hu i
    have hv : v i < N := by simpa [v, baseNode] using (z i).isLt
    simp only [Finset.mem_univ, if_true] at hu'
    omega
  have hbox (u : Node m) (hu : cell Finset.univ v u) : atNode N u ∈ box m := by
    intro i
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn'.le,
      (div_le_one hn').mpr (by exact_mod_cast (hcell u hu i).2.2)⟩
  have hv := hbox v (cellSelf _ _)
  have near (u : Node m) (hu : cell Finset.univ v u) : dist (atNode N v) (atNode N u) < δ := by
    apply (dist_pi_lt_iff hd).mpr
    intro i
    have h1 : (v i : ℝ) ≤ u i := by exact_mod_cast (hcell u hu i).1
    have h2 : (u i : ℝ) ≤ v i + 1 := by exact_mod_cast (hcell u hu i).2.1
    rw [Real.dist_eq, atNode, atNode, ← sub_div, abs_div, abs_of_pos hn', abs_of_nonpos (sub_nonpos.mpr h1)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hn'.le) mesh
  refine ⟨atNode N v, hv, ?_⟩
  rw [← dist_eq_norm]
  apply (dist_pi_lt_iff he).mpr
  intro i
  rw [Real.dist_eq]
  change |g (atNode N v) i| < ε
  have c (u) (hu : cell Finset.univ v u) : |g (atNode N v) i - g (atNode N u) i| < ε := by
    rw [← Real.dist_eq]
    exact (dist_pi_lt_iff he).mp (hdg _ hv _ (hbox u hu) (near u hu)) i
  have diff (a : Bit) (h : ∀ u, cell Finset.univ v u → f i u = a) : False :=
    hz (constantZero f _ _ v i (by simp) a h)
  rw [abs_lt]
  constructor
  · by_contra! h
    apply diff 1
    intro u hu
    have h1 : g (atNode N u) i < 0 := by linarith [(abs_lt.mp (c u hu)).1]
    have h2 : u i ≠ 0 := by
      intro hu0
      have hh := (hT (hbox u hu) i).1
      unfold g at h1
      rw [Pi.sub_apply, show atNode N u i = 0 by simp [atNode, hu0]] at h1
      linarith
    simp [f, h2, h1.le]
  · by_contra! h
    apply diff 0
    intro u hu
    have h1 : 0 < g (atNode N u) i := by linarith [(abs_lt.mp (c u hu)).2]
    have h2 : u i ≠ N := by
      intro huN
      have hh := (hT (hbox u hu) i).2
      unfold g at h1
      rw [Pi.sub_apply, show atNode N u i = 1 by simp [atNode, huN, hn.ne']] at h1
      linarith
    simp [f, h2, h1.not_ge]

private lemma cubeFixed {m : ℕ} (T : Vec m → Vec m) (hT : Set.MapsTo T (box m) (box m))
    (hc : ContinuousOn T (box m)) : ∃ x ∈ box m, T x = x := by
  obtain ⟨x, hx, hm⟩ := (boxCompact m).exists_isMinOn
    ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩ (hc.sub continuousOn_id).norm
  refine ⟨x, hx, ?_⟩
  by_contra h
  obtain ⟨y, hy, he⟩ := approx T hT hc _ (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  exact (not_lt.mpr (hm hy)) he



open MeasureTheory

private lemma dom01 {A : Regime} {x : ℝ} (hx : x ∈ A.dom) : x ∈ Set.Icc (0:ℝ) 1 := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | divisible => exact hx

private lemma oneDom (A : Regime) : (1:ℝ) ∈ A.dom := by cases A <;> simp [Regime.dom]

private lemma splitDom {A : Regime} {c x : ℝ} (hc : c ∈ A.dom) (hx : x ∈ A.dom) :
    min c x ∈ A.dom ∧ c - min c x ∈ A.dom := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hx
    rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num [Regime.dom]
  | divisible =>
    have h := le_min (dom01 hc).1 (dom01 hx).1
    exact ⟨⟨h, (min_le_left _ _).trans (dom01 hc).2⟩,
      ⟨sub_nonneg.mpr (min_le_left _ _), (sub_le_self _ h).trans (dom01 hc).2⟩⟩

private lemma pack {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hx : ∀ i, x i ∈ A.dom)
    (s : Finset (Fin n)) (c : ℝ) (hc : c ∈ A.dom) :
    ∃ y : Fin n → ℝ, (∀ i ∈ s, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i ∈ s, y i) ≤ c ∧
      ∀ w : ℝ, (∑ i ∈ s, y i * (if w ≤ p i then 1 else 0)) =
        min c (∑ i ∈ s, x i * (if w ≤ p i then 1 else 0)) := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s p hs
      obtain ⟨hm, hr⟩ := splitDom hc (hx i)
      obtain ⟨z, hz, hsum, heq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) _ hr
      let y := Function.update z i (min c (x i))
      have same (k) (hk : k ∈ s.erase i) : y k = z k :=
        Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
      have yi : y i = min c (x i) := Function.update_self _ _ _
      refine ⟨y, ?_, ?_, ?_⟩
      · intro k hk
        by_cases h : k = i
        · subst k; rw [yi]; exact ⟨hm, min_le_right _ _⟩
        · have t := Finset.mem_erase.mpr ⟨h, hk⟩
          rw [same k t]; exact hz k t
      · rw [← Finset.sum_erase_add _ _ hi, yi, Finset.sum_congr rfl same]
        exact le_sub_iff_add_le.mp hsum
      · intro w
        rw [← Finset.sum_erase_add _ (fun k => y k * (if w ≤ p k then 1 else 0)) hi,
          ← Finset.sum_erase_add _ (fun k => x k * (if w ≤ p k then 1 else 0)) hi,
          Finset.sum_congr rfl (show ∀ k ∈ s.erase i, y k * (if w ≤ p k then 1 else 0) =
            z k * (if w ≤ p k then 1 else 0) from fun k hk => by rw [same k hk]), heq, yi]
        let R := ∑ k ∈ s.erase i, x k * (if w ≤ p k then 1 else 0)
        change min (c - min c (x i)) R + _ = min c (R + _)
        split_ifs with h
        · have hn : 0 ≤ R := Finset.sum_nonneg fun k _ =>
            mul_nonneg (dom01 (hx k)).1 (by split <;> norm_num)
          simp only [mul_one, min_def]
          split_ifs <;> linarith
        · have hz' : R = 0 := Finset.sum_eq_zero fun k hk => by
            rw [if_neg (mt (fun h' => h'.trans (hmax k (Finset.mem_of_mem_erase hk))) h), mul_zero]
          simp [hz', min_eq_right (dom01 hc).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨x, by simp, by simpa using (dom01 hc).1, by simp [min_eq_right (dom01 hc).1]⟩

private noncomputable def mass {n : ℕ} (p x : Fin n → ℝ) (w : ℝ) : ℝ :=
  ∑ i, x i * (if w ≤ p i then 1 else 0)

private lemma linearCake {n : ℕ} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    IntegrableOn (mass p x) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi (0:ℝ), mass p x w) = ∑ i, p i * x i := by
  let f := fun i => (Set.Iic (p i)).indicator (fun _ => x i)
  have hf : ∀ i ∈ Finset.univ, IntegrableOn (f i) (Set.Ioi (0:ℝ)) := by
    intro i _
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    simp [Real.volume_Ioc]
  have eq : mass p x = fun w => ∑ i, f i w := by
    funext w
    simp [mass, f, Set.indicator, mul_ite]
  rw [eq]
  refine ⟨integrable_finsetSum _ hf, ?_⟩
  rw [integral_finsetSum _ hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left (hp i), smul_eq_mul]

private noncomputable def cake {n : ℕ} (p x : Fin n → ℝ) (c : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0:ℝ), min c (mass p x w)

private lemma best {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, x i ∈ A.dom) (c : ℝ) (hc : c ∈ A.dom) :
    IntegrableOn (fun w => min c (mass p x w)) (Set.Ioi 0) ∧
    (∃ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i, y i) ≤ c ∧
      cake p x c = ∑ i, p i * y i) ∧
    ∀ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) → (∑ i, y i) ≤ c →
      (∑ i, p i * y i) ≤ cake p x c := by
  obtain ⟨y, hy, hs, heq⟩ := pack p x hx Finset.univ c hc
  have h : (fun w => min c (mass p x w)) = mass p y := (funext heq).symm
  unfold cake
  rw [h]
  refine ⟨(linearCake p y hp).1, ⟨y, fun i => hy i (Finset.mem_univ _), hs,
    (linearCake p y hp).2⟩, ?_⟩
  intro z hz ht
  rw [← (linearCake p z hp).2]
  refine integral_mono (linearCake p z hp).1 (linearCake p y hp).1 ?_
  intro w
  rw [← h]
  apply le_min
  · apply le_trans _ ht
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (dom01 (hz i).1).1 (by split <;> norm_num)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i).2 (by split <;> norm_num)

private lemma fdCake {n m : ℕ} {A : Regime} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (hp : ∀ i j, 0 ≤ (b i).q (x i) j) (hx : ∀ i, InDom A (x i)) :
    FD A b x = ∑ j, cake (fun i => (b i).q (x i) j) (fun i => x i j) 1 := by
  let p := fun j i => (b i).q (x i) j
  let a := fun j i => x i j
  have opt (j) := best (p j) (a j) (fun i => hp i j) (fun i => hx i j) 1 (oneDom A)
  choose y hy hs hv using fun j => (opt j).2.1
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun i j => y j i, ⟨fun i j => (hy j i).1, hs⟩, fun i j => (hy j i).2, ?_⟩
    unfold dot
    rw [Finset.sum_comm (f := fun i j => (b i).q (x i) j * y j i)]
    exact Finset.sum_congr rfl fun j _ => hv j
  · rintro _ ⟨z, hz, hz', rfl⟩
    unfold dot
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => (opt j).2.2 (fun i => z i j)
      (fun i => ⟨hz.1 i j, hz' i j⟩) (hz.2 j)

private lemma sum_get {α : Type} (L : List α) (f : α → ℝ) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  calc
    _ = (List.map f (List.ofFn L.get)).sum := by rw [List.map_ofFn, List.sum_ofFn]; rfl
    _ = _ := by rw [List.ofFn_get]

private lemma mass_nonneg {m : ℕ} (H : FrozenHistory m) (j : Fin m) (w : ℝ) :
    0 ≤ layerMass H j w := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (e.amount.2 j).1 (by split <;> norm_num)

private lemma mass_append {m : ℕ} (H K : FrozenHistory m) (j : Fin m) (w : ℝ) :
    layerMass (H ++ K) j w = layerMass H j w + layerMass K j w := by
  simp [layerMass]

private lemma mass_integrable {m : ℕ} (H : FrozenHistory m) (j : Fin m) (F : ℝ → ℝ)
    (h0 : F 0 = 0) : IntegrableOn (fun w => F (layerMass H j w)) (Set.Ioi 0) := by
  induction H generalizing F with
  | nil => simp [layerMass, h0]
  | cons a H ih =>
    let I := Set.Iic (a.price j)
    have hi : MeasurableSet I := measurableSet_Iic
    let μ := volume.restrict (Set.Ioi (0:ℝ))
    have hμ : μ I ≠ ⊤ := by
      unfold μ I
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
      simp [Real.volume_Ioc]
    have hf : IntegrableOn (fun w => F (a.amount.1 j + layerMass H j w)) I μ := by
      have h := (ih (fun t => F (a.amount.1 j + t) - F (a.amount.1 j)) (by simp))
      have h' : IntegrableOn (fun w => F (a.amount.1 j + layerMass H j w) - F (a.amount.1 j)) I μ :=
        Integrable.integrableOn h
      simpa [Pi.add_def] using h'.add (integrableOn_const (C := F (a.amount.1 j)) hμ)
    have hg : IntegrableOn (fun w => F (layerMass H j w)) Iᶜ μ :=
      Integrable.integrableOn (ih F h0)
    have hfun : (fun w => F (layerMass (a::H) j w)) = I.piecewise
        (fun w => F (a.amount.1 j + layerMass H j w)) (fun w => F (layerMass H j w)) := by
      funext w
      by_cases h : w ≤ a.price j <;> simp [layerMass, I, Set.piecewise, h]
    rw [hfun]
    exact Integrable.piecewise hi hf hg

private lemma gamma_pos : 0 < gamma := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

private lemma split_int {m : ℕ} (H : FrozenHistory m) (j : Fin m) :
    IntegrableOn (fun w => splitFunction (a6Layer H j w)) (Set.Ioi 0) :=
  mass_integrable H j (fun t => splitFunction (min 1 t)) (by simp [splitFunction])

private lemma frozenFD {m : ℕ} (H : FrozenHistory m) (hh : H.Valid) :
    historyFD H = ∑ j, ∫ w in Set.Ioi (0:ℝ), min 1 (layerMass H j w) := by
  unfold historyFD
  rw [fdCake _ _ (fun i j => hh _ (List.get_mem H i) j) (fun i => (H.get i).amount.2)]
  apply Finset.sum_congr rfl
  intro j _
  unfold cake
  congr 1
  funext w
  exact congrArg (min (1:ℝ)) (sum_get H (fun e => e.amount.1 j * (if w ≤ e.price j then 1 else 0)))

private lemma capInt {m : ℕ} (H : FrozenHistory m) (j : Fin m) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun w => min c (layerMass H j w)) (Set.Ioi 0) :=
  mass_integrable H j (min c) (min_eq_right hc)

private lemma priceInt (a p : ℝ) (hp : 0 ≤ p) :
    IntegrableOn (fun w => a * (if w ≤ p then 1 else 0)) (Set.Ioi (0:ℝ)) ∧
    (∫ w in Set.Ioi (0:ℝ), a * (if w ≤ p then 1 else 0)) = p * a := by
  have h := linearCake (fun _ : Fin 1 => p) (fun _ => a) (fun _ => hp)
  unfold mass at h
  simpa using h

private lemma positiveGrad {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) {x : Vec m}
    (hx : x ∈ orthant m) (j : Fin m) : 0 ≤ gradient v x j := by
  let e : Vec m := Pi.single j 1
  have he : 0 ≤ e := Pi.single_nonneg.mpr zero_le_one
  let f := fun t : ℝ => x + t • e
  have hmap : Set.MapsTo f (Set.Ici 0) (orthant m) :=
    fun t ht => add_nonneg hx (smul_nonneg ht he)
  have h0 : f 0 = x := by simp [f]
  have hd : HasDerivAt f e 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have h := ((hv.2.2.2.1 _ (hmap (show (0:ℝ) ∈ Set.Ici 0 by simp))).hasFDerivWithinAt.comp_hasDerivWithinAt
    0 hd.hasDerivWithinAt hmap).nonneg_of_monotoneOn (uniqueDiffWithinAt_Ici 0).accPt
      (fun a ha b hb hab => hv.2.2.1 (hmap ha) (hmap hb)
        (add_le_add_right (smul_le_smul_of_nonneg_right hab he) _))
  rw [h0] at h
  exact h

private lemma positivePrice {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (x : Cube m) (j : Fin m) :
    0 ≤ aumann v x.1 j := by
  apply setIntegral_nonneg measurableSet_Icc
  exact fun t ht => positiveGrad hv (smul_nonneg ht.1 (show 0 ≤ x.1 from fun k => (x.2 k).1)) j

private lemma reachableValid {m : ℕ} {H : FrozenHistory m} (h : A6Reachable H) : H.Valid := by
  induction h with
  | initial => simp [FrozenHistory.Valid]
  | @step H v x _ hv _ ih =>
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact ih a ha
    · rw [List.mem_singleton.mp ha]; exact positivePrice hv x

private lemma priceExact {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (x : Cube m) :
    v x.1 = dot (aumann v x.1) x.1 := by
  let f := fun t : ℝ => t • x.1
  have hmap : Set.MapsTo f (Set.Ici 0) (orthant m) :=
    fun t ht => smul_nonneg ht (show 0 ≤ x.1 from fun j => (x.2 j).1)
  have hc : Continuous f := continuous_id.smul continuous_const
  let D := fun t => fderivWithin ℝ v (orthant m) (f t)
  have hd : ContinuousOn D (Set.Icc 0 1) :=
    hv.2.2.2.2.1.continuousOn.comp hc.continuousOn (fun _ ht => hmap ht.1)
  have hD : ContinuousOn (fun t => D t x.1) (Set.Icc 0 1) := hd.clm_apply continuousOn_const
  have deriv : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (v ∘ f) (D t x.1) t := by
    intro t ht
    have hf : HasDerivAt f x.1 t := by simpa [f] using (hasDerivAt_id' t).smul_const x.1
    exact ((hv.2.2.2.1 _ (hmap ht.1.le)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hf.hasDerivWithinAt hmap).hasDerivAt (Ici_mem_nhds ht.1)
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hv.2.2.2.1.continuousOn.comp hc.continuousOn (fun _ ht => hmap ht.1)) deriv
    (hD.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at ft
  have ee : (fun t => D t x.1) = fun t => ∑ j, D t (Pi.single j 1) * x.1 j := by
    funext t
    calc
      _ = D t (∑ j, Pi.single j (x.1 j)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        have eq : (Pi.single j (x.1 j) : Vec m) = x.1 j • (Pi.single j 1 : Vec m) := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        rw [eq, map_smul, smul_eq_mul, mul_comm]
  have hint (j : Fin m) (_ : j ∈ Finset.univ) :
      IntegrableOn (fun t => D t (Pi.single j 1) * x.1 j) (Set.Icc 0 1) :=
    ((hd.clm_apply continuousOn_const).mul continuousOn_const).integrableOn_Icc
  rw [ee, integral_finsetSum _ hint] at ft
  simp only [integral_mul_const, Function.comp_apply, show f 0 = 0 by simp [f],
    show f 1 = x.1 by simp [f], hv.1, sub_zero] at ft
  exact ft.symm

private lemma layerBound (a d u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (hd : 0 ≤ d) (hdu : d ≤ u)
    (ha1 : a ≤ 1) :
    let b := min 1 (a+d)
    gamma * (d - splitFunction b * u + splitFunction b - splitFunction a) ≤ b-a := by
  intro b
  have hb : a ≤ b := le_min ha1 (le_add_of_nonneg_right hd)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (b-1)).le
  rw [← Real.exp_add, show b-1+(a-b) = a-1 by ring] at he
  have hn : 0 ≤ Real.exp (b-1) - Real.exp (-1) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have gp := gamma_pos
  have hc (z : ℝ) : gamma * splitFunction z = Real.exp (z-1) - Real.exp (-1) :=
    mul_div_cancel₀ _ gp.ne'
  rw [show gamma * (d - splitFunction b * u + splitFunction b - splitFunction a) =
    gamma * d - gamma * splitFunction b * u + gamma * splitFunction b - gamma * splitFunction a by ring,
    hc, hc]
  have h := mul_le_mul_of_nonneg_left hdu hn
  unfold gamma
  by_cases hsat : 1 ≤ a+d
  · have eq : b = 1 := min_eq_left hsat
    rw [eq, sub_self, Real.exp_zero] at he h ⊢
    linarith only [he, h]
  · have eq : b = a+d := min_eq_right (le_of_not_ge hsat)
    rw [eq] at he h ⊢
    linarith only [he, h]

private lemma gain {m : ℕ} (H : FrozenHistory m) {v : Vec m → ℝ} (hv : DRConcave v)
    (x : Cube m) (j : Fin m) :
    let K := H ++ [freeze (drBuyer v) x]
    gamma * (aumann v x.1 j * x.1 j - a6Alpha K j * x.1 j + a6Alpha K j - a6Alpha H j) ≤
      (∫ w in Set.Ioi (0:ℝ), min 1 (layerMass K j w)) -
      (∫ w in Set.Ioi (0:ℝ), min 1 (layerMass H j w)) := by
  intro K
  have hi := priceInt (x.1 j) _ (positivePrice hv x j)
  have hk := split_int K j
  have hh := split_int H j
  have hi' := hk.mul_const (x.1 j)
  have hr := ((hi.1.sub hi').add hk).sub hh
  unfold a6Alpha
  rw [← hi.2, ← integral_mul_const, ← integral_sub' hi.1 hi', ← integral_add' (hi.1.sub hi') hk,
    ← integral_sub' ((hi.1.sub hi').add hk) hh, ← integral_const_mul,
    ← integral_sub (capInt K j zero_le_one) (capInt H j zero_le_one)]
  refine integral_mono (hr.const_mul gamma) ((capInt K j zero_le_one).sub (capInt H j zero_le_one)) ?_
  intro w
  let d := x.1 j * (if w ≤ aumann v x.1 j then 1 else 0)
  have hd : 0 ≤ d := mul_nonneg (x.2 j).1 (by split <;> norm_num)
  have hu : d ≤ x.1 j := mul_le_of_le_one_right (x.2 j).1 (by split <;> norm_num)
  have heq : min 1 (layerMass K j w) = min 1 (min 1 (layerMass H j w) + d) := by
    have h : layerMass K j w = layerMass H j w + d := by
      rw [mass_append]; simp [layerMass, freeze, drBuyer, d]
    rw [h]
    simp only [min_def]
    split_ifs <;> linarith
  simp only [a6Layer, heq, Pi.sub_apply, Pi.add_apply]
  exact layerBound _ d _ (le_min zero_le_one (mass_nonneg H j w)) (x.2 j).1 hd hu (min_le_left _ _)



private lemma increment {m : ℕ} (H : FrozenHistory m) (hH : A6Reachable H)
    (v : Vec m → ℝ) (hv : DRConcave v) (x : Cube m) (hx : condition1 H v x) :
    let H' := H ++ [freeze (drBuyer v) x]
    gamma * (v x.1 - dot (a6Alpha H') x.1 +
      (∑ j, a6Alpha H' j) - (∑ j, a6Alpha H j)) ≤ historyFD H' - historyFD H := by
  intro H'
  have hK : H'.Valid := reachableValid (A6Reachable.step hH hv hx)
  rw [priceExact hv x, frozenFD H' hK, frozenFD H (reachableValid hH)]
  unfold dot
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => gain H hv x j


private lemma alpha_mono {m : ℕ} (H K : FrozenHistory m) : a6Alpha H ≤ a6Alpha (H ++ K) := by
  intro j
  refine integral_mono (split_int H j) (split_int (H ++ K) j) ?_
  intro w
  apply div_le_div_of_nonneg_right _ gamma_pos.le
  refine sub_le_sub ?_ le_rfl
  apply Real.exp_le_exp.mpr
  refine sub_le_sub ?_ le_rfl
  unfold a6Layer
  rw [mass_append]
  exact min_le_min le_rfl (le_add_of_nonneg_right (mass_nonneg K j w))



private lemma finalDual {n m : ℕ} (v : Fin n → Vec m → ℝ)
    (hv : ∀ i, DRConcave (v i)) (ρ : Equiv.Perm (Fin n)) (x : Fin n → Cube m)
    (hx : A6Trace v ρ x) : ∀ i, ∀ y : Cube m,
    v i y.1 ≤ a6Beta v ρ x i + dot (a6Alpha (a6History v ρ x n)) y.1 := by
  intro i y
  obtain ⟨k, rfl⟩ := ρ.surjective i
  have step : a6History v ρ x (k.val + 1) =
      a6History v ρ x k.val ++ [freeze (drBuyer (v (ρ k))) (x (ρ k))] := by
    unfold a6History
    rw [List.take_succ_eq_append_getElem (by simpa using k.isLt : k.val < (List.finRange n).length)]
    simp
  have h := hx k y
  rw [← step] at h
  let K := ((List.finRange n).drop (k.val + 1)).map
    (fun l => freeze (drBuyer (v (ρ l))) (x (ρ l)))
  have full : a6History v ρ x n = a6History v ρ x (k.val+1) ++ K := by
    unfold a6History K
    rw [← List.map_append, List.take_append_drop, List.take_of_length_le (by simp)]
  have hm : dot (a6Alpha (a6History v ρ x (k.val+1))) y.1 ≤
      dot (a6Alpha (a6History v ρ x n)) y.1 := by
    rw [full]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (alpha_mono _ K j) (y.2 j).1
  unfold a6Beta
  rw [Equiv.symm_apply_apply]
  linarith only [h, hm]


private lemma boxOrth {m : ℕ} {x : Vec m} (hx : x ∈ box m) : x ∈ orthant m := fun j => (hx j).1

private lemma gradCont {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (j : Fin m) :
    ContinuousOn (fun x => gradient v x j) (orthant m) :=
  hv.2.2.2.2.1.continuousOn.clm_apply continuousOn_const

private lemma gradRay {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (j : Fin m)
    {x : Vec m} (hx : x ∈ box m) :
    ContinuousOn (fun t : ℝ => gradient v (t • x) j) (Set.Icc 0 1) :=
  (gradCont hv j).comp (continuous_id.smul continuous_const).continuousOn
    (fun _ ht => smul_nonneg ht.1 (show 0 ≤ x from boxOrth hx))

private lemma gradBound {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (j : Fin m)
    {x : Vec m} (hx : x ∈ box m) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    gradient v (t • x) j ≤ gradient v 0 j := by
  have h : t • x ∈ orthant m := smul_nonneg ht.1 (show 0 ≤ x from boxOrth hx)
  exact hv.2.2.2.2.2.1 0 (show 0 ≤ (0 : Vec m) from le_rfl) _ h h j

private lemma priceBound {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (j : Fin m)
    {x : Vec m} (hx : x ∈ box m) : aumann v x j ≤ gradient v 0 j := by
  have h := setIntegral_mono_on (μ := volume) (gradRay hv j hx).integrableOn_Icc
    (integrable_const (gradient v 0 j)) measurableSet_Icc (fun t ht => gradBound hv j hx ht)
  simpa [aumann] using h

private lemma priceCont {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (j : Fin m) :
    ContinuousOn (fun x => aumann v x j) (box m) := by
  unfold aumann
  apply continuousOn_of_dominated (bound := fun _ => gradient v 0 j)
  · exact fun _ hx => (gradRay hv j hx).integrableOn_Icc.aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (positiveGrad hv (smul_nonneg ht.1 (show 0 ≤ x from boxOrth hx)) j)]
    exact gradBound hv j hx ht
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (gradCont hv j).comp (show Continuous (fun y : Vec m => t • y) by fun_prop).continuousOn
      (fun y hy => smul_nonneg ht.1 (show 0 ≤ y from boxOrth hy))

private lemma splitBounds {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ splitFunction (min 1 a) ∧ splitFunction (min 1 a) ≤ 1 := by
  have h0 := le_min zero_le_one ha
  have h1 := min_le_left (1:ℝ) a
  unfold splitFunction
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) gamma_pos.le, ?_⟩
  rw [div_le_one gamma_pos]
  unfold gamma
  exact sub_le_sub (Real.exp_le_one_iff.mpr (by linarith)) le_rfl

private noncomputable def postLayer {m : ℕ} (H : FrozenHistory m) (v : Vec m → ℝ)
    (j : Fin m) (x : Vec m) (w : ℝ) : ℝ :=
  splitFunction (min 1 (layerMass H j w + x j * (if w ≤ aumann v x j then 1 else 0)))

private noncomputable def post {m : ℕ} (H : FrozenHistory m) (v : Vec m → ℝ) (x : Vec m) : Vec m :=
  fun j => ∫ w in Set.Ioi (0:ℝ), postLayer H v j x w

private lemma postEq {m : ℕ} (H : FrozenHistory m) (v : Vec m → ℝ) (j : Fin m) (x : Cube m) :
    postLayer H v j x.1 = fun w => splitFunction (a6Layer (H ++ [freeze (drBuyer v) x]) j w) := by
  funext w
  simp [postLayer, a6Layer, mass_append, show layerMass [freeze (drBuyer v) x] j w =
    x.1 j * (if w ≤ aumann v x.1 j then 1 else 0) by simp [layerMass, freeze, drBuyer]]

private lemma postCont {m : ℕ} (H : FrozenHistory m) {v : Vec m → ℝ} (hv : DRConcave v)
    (j : Fin m) : ContinuousOn (fun x => post H v x j) (box m) := by
  let M := gradient v 0 j
  let g := fun w => splitFunction (a6Layer H j w)
  let b := (Set.Iic M).indicator (fun _ => (1:ℝ))
  have ib : IntegrableOn b (Set.Ioi (0:ℝ)) := by
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    simp [Real.volume_Ioc]
  intro x hx
  unfold post
  apply continuousWithinAt_of_dominated (bound := g + b)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [postEq H v j (⟨y,hy⟩ : Cube m)]
    exact (split_int _ j).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine Filter.Eventually.of_forall fun w => ?_
    have h := splitBounds (add_nonneg (mass_nonneg H j w)
      (mul_nonneg (hy j).1 (show 0 ≤ (if w ≤ aumann v y j then (1:ℝ) else 0) by split <;> norm_num)))
    have hn : 0 ≤ g w := (splitBounds (mass_nonneg H j w)).1
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ postLayer H v j y w from h.1), Pi.add_apply]
    by_cases hw : w ≤ M
    · have hb : b w = 1 := by simp [b, hw]
      exact h.2.trans (by rw [hb]; exact le_add_of_nonneg_left hn)
    · have hp : ¬ w ≤ aumann v y j := fun h => hw (h.trans (priceBound hv j hy))
      simp [postLayer, hp, b, hw, g, a6Layer]
  · exact (split_int H j).add ib
  · have he : ∀ᵐ w : ℝ, w ≠ aumann v x j := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae he] with w hw
    have hi : ContinuousWithinAt (fun y => if w ≤ aumann v y j then (1:ℝ) else 0) (box m) x := by
      have hp := (priceCont hv j) x hx
      rcases lt_or_gt_of_ne hw with h|h
      · refine (continuousWithinAt_const (b := (1:ℝ))).congr_of_eventuallyEq ?_ (if_pos h.le)
        filter_upwards [Filter.Tendsto.eventually_const_lt h hp] with y hy
        exact if_pos (le_of_lt hy)
      · refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq ?_ (if_neg h.not_ge)
        filter_upwards [Filter.Tendsto.eventually_lt_const h hp] with y hy
        exact if_neg (not_le.mpr hy)
    unfold postLayer splitFunction
    exact (((continuousWithinAt_const.inf (continuousWithinAt_const.add
      ((continuous_apply j).continuousWithinAt.mul hi))).sub continuousWithinAt_const).rexp.sub
      continuousWithinAt_const).div_const _

private lemma tangent {m : ℕ} {v : Vec m → ℝ} (hv : DRConcave v) (x y : Cube m) :
    v y.1 - v x.1 ≤ dot (gradient v x.1) (y.1 - x.1) := by
  let u := y.1 - x.1
  let f := fun t : ℝ => x.1 + t • u
  have eq (t) : f t = (1-t) • x.1 + t • y.1 := by
    unfold f u
    rw [smul_sub, sub_smul, one_smul]; abel
  have hconc := hv.2.2.2.2.2.2
  have hx := boxOrth (x := x.1) x.2
  have hy := boxOrth (x := y.1) y.2
  have hmap : Set.MapsTo f (Set.Icc 0 1) (orthant m) := by
    intro t ht
    rw [eq]
    exact hconc.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hd : HasDerivAt f u 0 := by simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x.1
  have h0 : f 0 = x.1 := by simp [f]
  have d := (hv.2.2.2.1 _ (hmap (Set.left_mem_Icc.mpr zero_le_one))).hasFDerivWithinAt.comp_hasDerivWithinAt
    0 hd.hasDerivWithinAt hmap
  rw [h0] at d
  have form : (fderivWithin ℝ v (orthant m) x.1) u = dot (gradient v x.1) u := by
    let D := fderivWithin ℝ v (orthant m) x.1
    calc
      _ = D (∑ j, Pi.single j (u j)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e : (Pi.single j (u j) : Vec m) = u j • (Pi.single j 1 : Vec m) := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        rw [e, map_smul, smul_eq_mul, mul_comm]; rfl
  rw [← form]
  have hl := hasDerivWithinAt_iff_tendsto_slope.mp d
  have hh : Filter.Tendsto (slope (v ∘ f) 0) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((fderivWithin ℝ v (orthant m) x.1) u)) := by
    apply hl.mono_left
    exact le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
      (Filter.mem_of_superset (Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))
        (fun _ ht => ⟨⟨ht.1.le, ht.2⟩, ht.1.ne'⟩)))
  apply ge_of_tendsto hh
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have h := hconc.2 hx hy (sub_nonneg.mpr ht.2) ht.1.le (by ring)
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, h0, sub_zero, le_div_iff₀ ht.1, eq]
  simp only [smul_eq_mul] at h
  linarith only [h]

private lemma fixedDemand {m : ℕ} (H : FrozenHistory m) {v : Vec m → ℝ} (hv : DRConcave v) :
    ∃ x : Cube m, condition1 H v x := by
  let T := fun (x : Vec m) (j : Fin m) => max 0 (min 1 (x j + gradient v x j - post H v x j))
  have hT : Set.MapsTo T (box m) (box m) := fun x _ j =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hc : ContinuousOn T (box m) := by
    apply continuousOn_pi.mpr
    intro j
    exact continuousOn_const.sup (continuousOn_const.inf (((continuous_apply j).continuousOn.add
      ((gradCont hv j).mono (fun _ hx => boxOrth hx))).sub (postCont H hv j)))
  obtain ⟨x, hx, he⟩ := cubeFixed T hT hc
  let z : Cube m := ⟨x,hx⟩
  refine ⟨z, ?_⟩
  intro y
  have ep : a6Alpha (H ++ [freeze (drBuyer v) z]) = post H v x := by
    funext j
    change _ = ∫ w in Set.Ioi (0:ℝ), postLayer H v j z.1 w
    rw [postEq]; rfl
  rw [ep]
  have hle : dot (gradient v z.1) (y.1-z.1) ≤ dot (post H v x) y.1 - dot (post H v x) z.1 := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := congrFun he j
    unfold T at h
    have hy := y.2 j
    change y.1 j ∈ Set.Icc (0:ℝ) 1 at hy
    change gradient v x j * (y.1 j - x j) ≤ post H v x j * y.1 j - post H v x j * x j
    by_cases l : x j + gradient v x j - post H v x j ≤ 0
    · rw [max_eq_left ((min_le_right _ _).trans l)] at h
      have hl : gradient v x j ≤ post H v x j := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ y.1 j - x j by linarith [hy.1])]
    by_cases u : 1 ≤ x j + gradient v x j - post H v x j
    · rw [min_eq_left u, max_eq_right zero_le_one] at h
      have hl : post H v x j ≤ gradient v x j := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ x j - y.1 j by linarith [hy.2])]
    rw [min_eq_right (le_of_not_ge u), max_eq_right (le_of_not_ge l)] at h
    rw [show gradient v x j = post H v x j by linarith, mul_sub]
  linarith only [tangent hv z y, hle]


private lemma choiceOK {m : ℕ} (H : FrozenHistory m) {v : Vec m → ℝ} (hv : DRConcave v) :
    condition1 H v (a6Choice H v) := by
  unfold a6Choice
  rw [dif_pos (fixedDemand H hv)]
  exact Classical.choose_spec _

private lemma next {n m : ℕ} (v : Fin n → Vec m → ℝ) (ρ : Equiv.Perm (Fin n))
    (x : Fin n → Cube m) (k : Fin n) :
    a6History v ρ x (k.val + 1) =
      a6History v ρ x k.val ++ [freeze (drBuyer (v (ρ k))) (x (ρ k))] := by
  unfold a6History
  rw [List.take_succ_eq_append_getElem (by simp : k.val < (List.finRange n).length)]
  simp

private lemma sumOrder {n : ℕ} (ρ : Equiv.Perm (Fin n)) (f : Fin n → ℝ) :
    ((List.finRange n).map (fun k => f (ρ k))).sum = ∑ i, f i := by
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp ρ f

private lemma totalGain {n m : ℕ} (v : Fin n → Vec m → ℝ) (hv : ∀ i, DRConcave (v i))
    (ρ : Equiv.Perm (Fin n)) (x : Fin n → Cube m) (hx : A6Trace v ρ x) :
    A6Reachable (a6History v ρ x n) ∧
      gamma * ((∑ i, a6Beta v ρ x i) + ∑ j, a6Alpha (a6History v ρ x n) j) ≤
        historyFD (a6History v ρ x n) := by
  let B := fun t => (((List.finRange n).take t).map (fun k => a6Beta v ρ x (ρ k))).sum
  have aux (t : ℕ) (ht : t ≤ n) : A6Reachable (a6History v ρ x t) ∧
      gamma * (B t + ∑ j, a6Alpha (a6History v ρ x t) j) ≤ historyFD (a6History v ρ x t) := by
    induction t with
    | zero =>
      have h : A6Reachable (a6History v ρ x 0) := by simp [a6History]; exact A6Reachable.initial
      refine ⟨h, ?_⟩
      rw [frozenFD _ (reachableValid h)]
      simp [B, a6History, a6Alpha, a6Layer, layerMass, splitFunction]
    | succ t ih =>
      let k : Fin n := ⟨t,ht⟩
      obtain ⟨hr, hg⟩ := ih (Nat.le_of_succ_le ht)
      have step : a6History v ρ x (t+1) =
          a6History v ρ x t ++ [freeze (drBuyer (v (ρ k))) (x (ρ k))] := next v ρ x k
      have inc := increment _ hr _ (hv (ρ k)) (x (ρ k)) (hx k)
      dsimp only at inc
      rw [← step] at inc
      have be : B (t+1) = B t + (v (ρ k) (x (ρ k)).1 -
          dot (a6Alpha (a6History v ρ x (t+1))) (x (ρ k)).1) := by
        unfold B
        rw [List.take_succ_eq_append_getElem (by simpa using ht : t < (List.finRange n).length)]
        simp [a6Beta, k]
      constructor
      · rw [step]; exact A6Reachable.step hr (hv (ρ k)) (hx k)
      · rw [be]
        linarith only [inc, hg]
  have he := aux n le_rfl
  have bn : B n = ∑ i, a6Beta v ρ x i := by
    unfold B
    rw [List.take_of_length_le (by simp)]
    exact sumOrder ρ _
  rwa [bn] at he

private lemma dualBound {n m : ℕ} (v : Fin n → Vec m → ℝ) (hv : ∀ i, DRConcave (v i))
    (ρ : Equiv.Perm (Fin n)) (x : Fin n → Cube m) (hx : A6Trace v ρ x) :
    Opt .divisible (fun i => drBuyer (v i)) ≤
      (∑ i, a6Beta v ρ x i) + ∑ j, a6Alpha (a6History v ρ x n) j := by
  let p := a6Alpha (a6History v ρ x n)
  have hp (j) : 0 ≤ p j := integral_nonneg fun w => (splitBounds (mass_nonneg _ _ w)).1
  apply csSup_le
  · exact ⟨_, 0, ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine le_trans (Finset.sum_le_sum (fun i _ => finalDual v hv ρ x hx i ⟨y i, hy.1 i⟩)) ?_
    rw [Finset.sum_add_distrib]
    apply add_le_add_right
    unfold dot
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (hp j) (hy.2 j)

private lemma historyValue {n m : ℕ} (v : Fin n → Vec m → ℝ) (hv : ∀ i, DRConcave (v i))
    (ρ : Equiv.Perm (Fin n)) (x : Fin n → Cube m) (hr : A6Reachable (a6History v ρ x n)) :
    historyFD (a6History v ρ x n) = FD .divisible (fun i => drBuyer (v i)) (fun i => (x i).1) := by
  rw [frozenFD _ (reachableValid hr), fdCake _ _ (fun i => positivePrice (hv i) (x i)) (fun i => (x i).2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold cake
  congr 1
  funext w
  apply congrArg (min (1:ℝ))
  unfold layerMass a6History
  rw [List.take_of_length_le (by simp), List.map_map]
  exact sumOrder ρ (fun i => (x i).1 j * (if w ≤ aumann (v i) (x i).1 j then 1 else 0))

private lemma competitive {n m : ℕ} (v : Fin n → Vec m → ℝ) (hv : ∀ i, DRConcave (v i))
    (ρ : Equiv.Perm (Fin n)) :
    gamma * Opt .divisible (fun i => drBuyer (v i)) ≤ FD .divisible (fun i => drBuyer (v i))
      (fdRun (alg6 n m) () ρ (fun i => drBuyer (v i))) := by
  let b := fun i => drBuyer (v i)
  let x := fun i => a6Choice (savedState (alg6 n m) () ρ b i) (v i)
  have state (t : ℕ) (ht : t ≤ n) :
      fdState (alg6 n m) () ρ b t = a6History v ρ x t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let k : Fin n := ⟨t,ht⟩
      have he : x (ρ k) = a6Choice (fdState (alg6 n m) () ρ b t) (v (ρ k)) := by
        unfold x savedState
        rw [Equiv.symm_apply_apply]
      have step : a6History v ρ x (t+1) = a6History v ρ x t ++
          [freeze (drBuyer (v (ρ k))) (x (ρ k))] := next v ρ x k
      rw [step, he, ← ih (Nat.le_of_succ_le ht)]
      simp only [alg6, b, fdState, dif_pos (show t < n from ht), drBuyer, k]
  have trace : A6Trace v ρ x := by
    intro k
    rw [← state _ k.isLt.le]
    unfold x
    simp only [savedState, Equiv.symm_apply_apply]
    exact choiceOK _ (hv _)
  obtain ⟨hr, hg⟩ := totalGain v hv ρ x trace
  rw [historyValue v hv ρ x hr] at hg
  exact (mul_le_mul_of_nonneg_left (dualBound v hv ρ x trace) gamma_pos.le).trans hg

end CubeProof

theorem solution {n m : ℕ} (v : Fin n → Vec m → ℝ)
    (hv : ∀ i, DRConcave (v i)) (ρ : Equiv.Perm (Fin n)) :
    (∀ i, condition1 (savedState (alg6 n m) () ρ (fun j => drBuyer (v j)) i)
      (v i) ((alg6 n m).step
        (savedState (alg6 n m) () ρ (fun j => drBuyer (v j)) i) i (drBuyer (v i))).1) ∧
    gamma * Opt .divisible (fun i => drBuyer (v i)) ≤
      FD .divisible (fun i => drBuyer (v i))
        (fdRun (alg6 n m) () ρ (fun i => drBuyer (v i))) := by
  exact ⟨fun i => CubeProof.choiceOK _ (hv i), CubeProof.competitive v hv ρ⟩
