-- Prove2me | solution 1 for OnlineWass.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:59:58.896697+00:00
-- url     : https://prove2.me/submissions/fda1d7d6-0539-4f7a-a66c-440ba84c0961

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_4b.hex_36.Def_OnlineWass_benchmarks

open Set Filter MeasureTheory
open scoped Topology

namespace OnlineWassPortLem1

open OnlineWass

/-! ### 1. Dyadic coordinate-bisection measurable argmax -/

private abbrev CoordBox (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

private def coordBoxSet {d : ℕ} (b : CoordBox d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j => Set.Icc (b.1 j) (b.2 j)

private noncomputable def coordBoxMid {d : ℕ} (b : CoordBox d) : Fin d → ℝ :=
  fun j => (b.1 j + b.2 j) / 2

private noncomputable def splitLeft {d : ℕ} (j : Fin d) (b : CoordBox d) : CoordBox d :=
  (b.1, Function.update b.2 j ((b.1 j + b.2 j) / 2))

private noncomputable def splitRight {d : ℕ} (j : Fin d) (b : CoordBox d) : CoordBox d :=
  (Function.update b.1 j ((b.1 j + b.2 j) / 2), b.2)

private lemma coordBoxSet_isClosed {d : ℕ} (b : CoordBox d) : IsClosed (coordBoxSet b) :=
  isClosed_set_pi fun _ _ => isClosed_Icc

private lemma coordBoxSet_splitLeft_subset {d : ℕ} (j : Fin d) {b : CoordBox d} :
    coordBoxSet (splitLeft j b) ⊆ coordBoxSet b := by
  intro x hx i _
  have hxi := hx i (mem_univ i)
  by_cases hij : i = j
  · subst hij; simp only [splitLeft, Function.update_self, mem_Icc] at hxi; exact ⟨hxi.1, by linarith⟩
  · simpa [splitLeft, Function.update_of_ne hij] using hxi

private lemma coordBoxSet_splitRight_subset {d : ℕ} (j : Fin d) {b : CoordBox d} :
    coordBoxSet (splitRight j b) ⊆ coordBoxSet b := by
  intro x hx i _
  have hxi := hx i (mem_univ i)
  by_cases hij : i = j
  · subst hij; simp only [splitRight, Function.update_self, mem_Icc] at hxi; exact ⟨by linarith, hxi.2⟩
  · simpa [splitRight, Function.update_of_ne hij] using hxi

private lemma coordBoxSet_subset_union_split {d : ℕ} (j : Fin d) {b : CoordBox d} :
    coordBoxSet b ⊆ coordBoxSet (splitLeft j b) ∪ coordBoxSet (splitRight j b) := by
  intro x hx
  by_cases hmid : x j ≤ (b.1 j + b.2 j) / 2
  · left; intro i _
    by_cases hij : i = j
    · subst hij; simpa [splitLeft, Function.update_self] using And.intro (hx i (mem_univ i)).1 hmid
    · simpa [splitLeft, Function.update_of_ne hij] using hx i (mem_univ i)
  · right; push Not at hmid; intro i _
    by_cases hij : i = j
    · subst hij; simpa [splitRight, Function.update_self] using And.intro hmid.le (hx i (mem_univ i)).2
    · simpa [splitRight, Function.update_of_ne hij] using hx i (mem_univ i)

private lemma coordBoxMid_mem {d : ℕ} {b : CoordBox d} (hb : ∀ i, b.1 i ≤ b.2 i) :
    coordBoxMid b ∈ coordBoxSet b := fun i _ =>
  ⟨by dsimp [coordBoxMid]; linarith [hb i], by dsimp [coordBoxMid]; linarith [hb i]⟩

private lemma dist_le_of_mem_coordBoxSet {d : ℕ} {b : CoordBox d} {x y : Fin d → ℝ}
    (hx : x ∈ coordBoxSet b) (hy : y ∈ coordBoxSet b) {w : ℝ} (hw : 0 ≤ w)
    (hwidth : ∀ i, b.2 i - b.1 i ≤ w) : dist x y ≤ w := by
  rw [dist_pi_le_iff hw]; intro i; rw [Real.dist_eq, abs_le]
  have hxi : b.1 i ≤ x i ∧ x i ≤ b.2 i := hx i (mem_univ i)
  have hyi : b.1 i ≤ y i ∧ y i ≤ b.2 i := hy i (mem_univ i)
  constructor <;> linarith [hwidth i]

private lemma splitLeft_le {d : ℕ} (j : Fin d) {b : CoordBox d} (hb : ∀ i, b.1 i ≤ b.2 i)
    (i : Fin d) : (splitLeft j b).1 i ≤ (splitLeft j b).2 i := by
  by_cases hij : i = j
  · subst hij; simp only [splitLeft, Function.update_self]; linarith [hb i]
  · simpa [splitLeft, Function.update_of_ne hij] using hb i

private lemma splitRight_le {d : ℕ} (j : Fin d) {b : CoordBox d} (hb : ∀ i, b.1 i ≤ b.2 i)
    (i : Fin d) : (splitRight j b).1 i ≤ (splitRight j b).2 i := by
  by_cases hij : i = j
  · subst hij; simp only [splitRight, Function.update_self]; linarith [hb i]
  · simpa [splitRight, Function.update_of_ne hij] using hb i

private lemma splitLeft_width {d : ℕ} (j : Fin d) (b : CoordBox d) (i : Fin d) :
    (splitLeft j b).2 i - (splitLeft j b).1 i =
      if i = j then (b.2 i - b.1 i) * (1 / 2 : ℝ) else b.2 i - b.1 i := by
  by_cases hij : i = j
  · subst hij; simp only [splitLeft, Function.update_self, ↓reduceIte]; ring
  · simp [splitLeft, hij]

private lemma splitRight_width {d : ℕ} (j : Fin d) (b : CoordBox d) (i : Fin d) :
    (splitRight j b).2 i - (splitRight j b).1 i =
      if i = j then (b.2 i - b.1 i) * (1 / 2 : ℝ) else b.2 i - b.1 i := by
  by_cases hij : i = j
  · subst hij; simp only [splitRight, Function.update_self, ↓reduceIte]; ring
  · simp [splitRight, hij]

private lemma div_mod_step {d : ℕ} (hd : 0 < d) (n : ℕ) (i : Fin d) :
    (n + 1) / d + (if i.1 < (n + 1) % d then 1 else 0) =
      n / d + (if i.1 < n % d then 1 else 0) + (if i = ⟨n % d, Nat.mod_lt n hd⟩ then 1 else 0) := by
  have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hmlt : n % d < d := Nat.mod_lt n hd
  by_cases hwrap : n % d + 1 = d
  · have hsucc : n + 1 = d * (n / d + 1) := by linarith
    have hdiv : (n + 1) / d = n / d + 1 := by rw [hsucc, Nat.mul_div_right _ hd]
    have hmod : (n + 1) % d = 0 := by rw [hsucc, Nat.mul_mod_right]
    have hi_le : i.1 ≤ n % d := by omega
    by_cases hij : i = ⟨n % d, hmlt⟩
    · subst hij; simp [hdiv, hmod]
    · have hi_lt : i.1 < n % d := lt_of_le_of_ne hi_le (fun h => hij (Fin.ext h))
      simp [hdiv, hmod, hij, hi_lt]
  · have hlt : n % d + 1 < d := by omega
    have hdiv : (n + 1) / d = n / d := by
      have h1 : n + 1 = n % d + 1 + d * (n / d) := by linarith
      rw [h1, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : (n + 1) % d = n % d + 1 := by
      have h1 : n + 1 = n % d + 1 + d * (n / d) := by linarith
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    by_cases hij : i = ⟨n % d, hmlt⟩
    · subst hij; simp [hdiv, hmod]
    · have hi_ne : i.1 ≠ n % d := fun h => hij (Fin.ext h)
      have hiff : (i.1 < n % d + 1) ↔ (i.1 < n % d) := by omega
      simp [hdiv, hmod, hij, hiff]

private lemma exists_measurable_argmax_compact_box {d : ℕ} {Y : Type*} [MeasurableSpace Y]
    {F : Y → Set (Fin d → ℝ)} {u : (Fin d → ℝ) → Y → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hF_ne : ∀ y, (F y).Nonempty)
    (hF_comp : ∀ y, IsCompact (F y))
    (hF_box : ∀ y, ∀ x ∈ F y, ∀ j, x j ∈ Icc (-R) R)
    (hu_cont : ∀ y, ContinuousOn (fun x => u x y) (F y))
    (hmeas_ne : ∀ (a b : Fin d → ℝ),
      MeasurableSet {y | (F y ∩ Set.univ.pi fun j => Icc (a j) (b j)).Nonempty})
    (hmeas_val : ∀ (a b : Fin d → ℝ),
      Measurable fun y => sSup ((fun x => u x y) '' (F y ∩ Set.univ.pi fun j => Icc (a j) (b j)))) :
    ∃ s : Y → (Fin d → ℝ), Measurable s ∧
      ∀ y, s y ∈ F y ∧ ∀ x ∈ F y, u x y ≤ u (s y) y := by
  classical
  by_cases hd : d = 0
  · subst hd
    refine ⟨fun _ => 0, measurable_const, fun y => ?_⟩
    obtain ⟨x₀, hx₀⟩ := hF_ne y
    have h0 : (0 : Fin 0 → ℝ) = x₀ := Subsingleton.elim _ _
    exact ⟨h0 ▸ hx₀, fun x _ => by rw [Subsingleton.elim x 0]⟩
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let b₀ : CoordBox d := (fun _ => -R, fun _ => R)
    have hF_sub : ∀ y, F y ⊆ coordBoxSet b₀ := fun y x hx j _ => hF_box y x hx j
    have hval_full_meas : Measurable fun y => sSup ((fun x => u x y) '' F y) := by
      have heq : (fun y => sSup ((fun x => u x y) '' F y)) =
          fun y => sSup ((fun x => u x y) '' (F y ∩ Set.univ.pi fun j => Icc (b₀.1 j) (b₀.2 j))) := by
        ext y
        have hinter : F y ∩ Set.univ.pi (fun j => Icc (b₀.1 j) (b₀.2 j)) = F y :=
          Set.inter_eq_left.mpr (hF_sub y)
        rw [hinter]
      rw [heq]; exact hmeas_val b₀.1 b₀.2
    let goLeft : (n : ℕ) → CoordBox d → Y → Prop := fun n b y =>
      let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      let bl := splitLeft j b
      (F y ∩ coordBoxSet bl).Nonempty ∧
        sSup ((fun x => u x y) '' (F y ∩ coordBoxSet bl)) = sSup ((fun x => u x y) '' F y)
    have hgoLeft_meas : ∀ n b, MeasurableSet {y | goLeft n b y} := fun n b => by
      let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      let bl := splitLeft j b
      exact (hmeas_ne bl.1 bl.2).inter (measurableSet_eq_fun (hmeas_val bl.1 bl.2) hval_full_meas)
    let seqBox : Y → ℕ → CoordBox d := fun y => Nat.rec b₀ fun n b =>
      let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      if goLeft n b y then splitLeft j b else splitRight j b
    let boxPool : ℕ → Finset (CoordBox d) := Nat.rec {b₀} fun n S =>
      let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      S.biUnion fun b => {splitLeft j b, splitRight j b}
    have hpool : ∀ n y, seqBox y n ∈ boxPool n := by
      intro n; induction n with
      | zero => intro y; simp [seqBox, boxPool]
      | succ n ih =>
        intro y
        let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
        have hnext : seqBox y (n + 1) =
            if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
            else splitRight j (seqBox y n) := rfl
        rw [hnext]
        change (if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
          else splitRight j (seqBox y n)) ∈
          (boxPool n).biUnion fun b => {splitLeft j b, splitRight j b}
        rw [Finset.mem_biUnion]; refine ⟨seqBox y n, ih y, ?_⟩; split_ifs <;> simp
    have hbox_meas : ∀ n b, MeasurableSet {y | seqBox y n = b} := by
      intro n; induction n with
      | zero =>
        intro b
        by_cases h : b₀ = b
        · have : {y : Y | seqBox y 0 = b} = Set.univ := by ext y; simp [seqBox, h]
          rw [this]; exact MeasurableSet.univ
        · have : {y : Y | seqBox y 0 = b} = ∅ := by ext y; simp [seqBox, h]
          rw [this]; exact MeasurableSet.empty
      | succ n ih =>
        intro b'
        let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
        have heq : {y | seqBox y (n + 1) = b'} =
            ⋃ b ∈ boxPool n, {y | seqBox y n = b} ∩
              ((if splitLeft j b = b' then {y | goLeft n b y} else ∅) ∪
               (if splitRight j b = b' then {y | ¬ goLeft n b y} else ∅)) := by
          ext y; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_union, exists_prop]
          constructor
          · intro hy; refine ⟨seqBox y n, hpool n y, rfl, ?_⟩
            change (if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
              else splitRight j (seqBox y n)) = b' at hy
            by_cases hg : goLeft n (seqBox y n) y
            · left; simp only [hg, ↓reduceIte] at hy; simp [hy, hg]
            · right; simp only [hg, ↓reduceIte] at hy; simp [hy, hg]
          · rintro ⟨b, _, rfl, hlr⟩
            change (if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
              else splitRight j (seqBox y n)) = b'
            rcases hlr with hl | hr
            · split_ifs at hl with hEq
              · have hg : goLeft n (seqBox y n) y := hl; simp [hg, hEq]
              · exact False.elim hl
            · split_ifs at hr with hEq
              · have hg : ¬ goLeft n (seqBox y n) y := hr; simp [hg, hEq]
              · exact False.elim hr
        rw [heq]
        refine Finset.measurableSet_biUnion _ fun b _ => (ih b).inter ?_
        refine MeasurableSet.union ?_ ?_
        · split_ifs
          · exact hgoLeft_meas n b
          · exact MeasurableSet.empty
        · split_ifs
          · exact (hgoLeft_meas n b).compl
          · exact MeasurableSet.empty
    let xn : ℕ → Y → Fin d → ℝ := fun n y => coordBoxMid (seqBox y n)
    have hxn_meas : ∀ n, Measurable (xn n) := fun n U _ => by
      have hpre : xn n ⁻¹' U =
          ⋃ b ∈ (boxPool n).filter (fun b => coordBoxMid b ∈ U), {y | seqBox y n = b} := by
        ext y; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, mem_ofPred_eq, exists_prop, xn]
        exact ⟨fun hy => ⟨seqBox y n, ⟨hpool n y, hy⟩, rfl⟩, fun ⟨b, ⟨_, hbU⟩, heq⟩ => heq ▸ hbU⟩
      rw [hpre]; exact Finset.measurableSet_biUnion _ fun b _ => hbox_meas n b
    have hbox_inv : ∀ y n,
        (∀ i, (seqBox y n).1 i ≤ (seqBox y n).2 i) ∧
        (∀ i : Fin d, (seqBox y n).2 i - (seqBox y n).1 i =
          (2 * R) * (1 / 2 : ℝ) ^ (n / d + if i.1 < n % d then 1 else 0)) := by
      intro y n; induction n with
      | zero => refine ⟨fun _ => by dsimp [seqBox, b₀]; linarith, fun i => by simp [seqBox, b₀]; ring⟩
      | succ n ih =>
        obtain ⟨hle, hwid⟩ := ih
        let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
        have hnext : seqBox y (n + 1) =
            if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
            else splitRight j (seqBox y n) := rfl
        rw [hnext]; split_ifs
        · refine ⟨splitLeft_le j hle, fun i => ?_⟩
          rw [splitLeft_width, div_mod_step hd_pos n i, hwid i]
          by_cases hij : i = j <;> simp [hij, j, pow_succ, mul_assoc]
        · refine ⟨splitRight_le j hle, fun i => ?_⟩
          rw [splitRight_width, div_mod_step hd_pos n i, hwid i]
          by_cases hij : i = j <;> simp [hij, j, pow_succ, mul_assoc]
    have hwidth_le : ∀ y n i, (seqBox y n).2 i - (seqBox y n).1 i ≤
        (2 * R) * (1 / 2 : ℝ) ^ (n / d) := fun y n i => by
      rw [(hbox_inv y n).2 i]; split_ifs
      · rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n / d)]
      · simp
    have hbox_anti : ∀ y {m n}, m ≤ n → coordBoxSet (seqBox y n) ⊆ coordBoxSet (seqBox y m) := by
      intro y m n hmn; induction hmn with
      | refl => exact Subset.rfl
      | @step k _ ih =>
        refine Subset.trans ?_ ih
        change coordBoxSet (if goLeft k (seqBox y k) y then splitLeft _ (seqBox y k)
          else splitRight _ (seqBox y k)) ⊆ coordBoxSet (seqBox y k)
        split_ifs
        · exact coordBoxSet_splitLeft_subset _
        · exact coordBoxSet_splitRight_subset _
    have hmax_in : ∀ y n, ∃ z ∈ F y ∩ coordBoxSet (seqBox y n),
        ∀ x ∈ F y, u x y ≤ u z y := by
      intro y n
      have hfull_max : ∃ z ∈ F y, ∀ x ∈ F y, u x y ≤ u z y :=
        (hF_comp y).exists_isMaxOn (hF_ne y) (hu_cont y)
      have hsup_eq : ∀ z ∈ F y, (∀ x ∈ F y, u x y ≤ u z y) →
          u z y = sSup ((fun x => u x y) '' F y) := fun z hz hmax =>
        (show IsGreatest ((fun x => u x y) '' F y) (u z y) from
          ⟨⟨z, hz, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩).csSup_eq.symm
      induction n with
      | zero => obtain ⟨z, hz, hmax⟩ := hfull_max; exact ⟨z, ⟨hz, hF_sub y hz⟩, hmax⟩
      | succ n ih =>
        obtain ⟨z, ⟨hzF, hzB⟩, hzmax⟩ := ih
        let j : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
        have hnext : seqBox y (n + 1) =
            if goLeft n (seqBox y n) y then splitLeft j (seqBox y n)
            else splitRight j (seqBox y n) := rfl
        rw [hnext]
        by_cases hg : goLeft n (seqBox y n) y
        · simp only [hg, ↓reduceIte]
          have hcompL : IsCompact (F y ∩ coordBoxSet (splitLeft j (seqBox y n))) :=
            (hF_comp y).inter_right (coordBoxSet_isClosed _)
          obtain ⟨z', hz'mem, hz'max⟩ :=
            hcompL.exists_isMaxOn hg.1 ((hu_cont y).mono Set.inter_subset_left)
          have hz'val : u z' y = sSup ((fun x => u x y) '' F y) := by
            rw [← hg.2]
            exact (show IsGreatest ((fun x => u x y) ''
                (F y ∩ coordBoxSet (splitLeft j (seqBox y n)))) (u z' y) from
              ⟨⟨z', hz'mem, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hz'max hx⟩).csSup_eq.symm
          exact ⟨z', hz'mem, fun x hx => by rw [hz'val, ← hsup_eq z hzF hzmax]; exact hzmax x hx⟩
        · simp only [hg, ↓reduceIte]
          rcases coordBoxSet_subset_union_split j hzB with hzL | hzR
          · exfalso; apply hg; refine ⟨⟨z, hzF, hzL⟩, ?_⟩
            have hgr : IsGreatest ((fun x => u x y) ''
                (F y ∩ coordBoxSet (splitLeft j (seqBox y n)))) (u z y) :=
              ⟨⟨z, ⟨hzF, hzL⟩, rfl⟩, by rintro _ ⟨x, ⟨hxF, _⟩, rfl⟩; exact hzmax x hxF⟩
            rw [hgr.csSup_eq, hsup_eq z hzF hzmax]
          · exact ⟨z, ⟨hzF, hzR⟩, hzmax⟩
    have hpow_zero : Tendsto (fun n : ℕ => (2 * R) * (1 / 2 : ℝ) ^ (n / d)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ => n / d) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b * d, fun n hn => (Nat.le_div_iff_mul_le hd_pos).mpr hn⟩
      have hp : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (hp.comp hdiv).const_mul (2 * R)
    have hcauchy : ∀ y, CauchySeq (fun n => xn n y) := fun y => by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have hxm : xn m y ∈ coordBoxSet (seqBox y N) := hbox_anti y hm (coordBoxMid_mem (hbox_inv y m).1)
      have hxn' : xn n y ∈ coordBoxSet (seqBox y N) := hbox_anti y hn (coordBoxMid_mem (hbox_inv y n).1)
      have hdist : dist (xn m y) (xn n y) ≤ (2 * R) * (1 / 2 : ℝ) ^ (N / d) :=
        dist_le_of_mem_coordBoxSet hxm hxn' (by positivity) (hwidth_le y N)
      have hlt : (2 * R) * (1 / 2 : ℝ) ^ (N / d) < ε := by
        have := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
      exact hdist.trans_lt hlt
    let s : Y → Fin d → ℝ := fun y => limUnder atTop (fun n => xn n y)
    have htend : ∀ y, Tendsto (fun n => xn n y) atTop (𝓝 (s y)) := fun y =>
      (cauchySeq_tendsto_of_complete (hcauchy y)).choose_spec |> fun hlim => tendsto_nhds_limUnder ⟨_, hlim⟩
    have hs_meas : Measurable s :=
      (stronglyMeasurable_of_tendsto atTop (fun n => (hxn_meas n).stronglyMeasurable)
        (tendsto_pi_nhds.mpr htend)).measurable
    refine ⟨s, hs_meas, fun y => ?_⟩
    choose zn hzn_mem hzn_max using hmax_in y
    have hzn_tend : Tendsto zn atTop (𝓝 (s y)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (htend y)) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hpow_zero) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have h1 : dist (zn n) (xn n y) ≤ (2 * R) * (1 / 2 : ℝ) ^ (n / d) :=
        dist_le_of_mem_coordBoxSet (hzn_mem n).2 (coordBoxMid_mem (hbox_inv y n).1)
          (by positivity) (hwidth_le y n)
      have h2 : (2 * R) * (1 / 2 : ℝ) ^ (n / d) < ε / 2 := by
        have := hN₂ n (le_of_max_le_right hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
      have h3 : dist (xn n y) (s y) < ε / 2 := hN₁ n (le_of_max_le_left hn)
      calc dist (zn n) (s y) ≤ dist (zn n) (xn n y) + dist (xn n y) (s y) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt h2) h3
        _ = ε := add_halves ε
    have hs_mem : s y ∈ F y := (hF_comp y).isClosed.isSeqClosed (fun n => (hzn_mem n).1) hzn_tend
    refine ⟨hs_mem, fun x hx => ?_⟩
    have hu_lim : Tendsto (fun n => u (zn n) y) atTop (𝓝 (u (s y) y)) :=
      (hu_cont y (s y) hs_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzn_tend
          (Eventually.of_forall fun n => (hzn_mem n).1))
    exact ge_of_tendsto hu_lim (Eventually.of_forall fun n => hzn_max n x hx)

/-! ### 2. Continuity, separability, and measurable offline optimizer -/

private lemma dist_f_g_le {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : Fin k → ℝ} (hx : x ∈ M.X) (θ θ' : Θ) :
    |M.f x θ - M.f x θ'| ≤ dist θ θ' ∧ ∀ i : Fin m, |M.g x θ i - M.g x θ' i| ≤ dist θ θ' := by
  have hbdd : BddAbove ((fun y => ‖((M.f y θ, M.g y θ) : ℝ × (Fin m → ℝ)) - (M.f y θ', M.g y θ')‖) '' M.X) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_sub, Real.norm_eq_abs]
      linarith [abs_sub (M.f y θ) (M.f y θ'), hA.abs_f_le y hy θ, hA.abs_f_le y hy θ']
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i
      simp only [Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs]; rw [abs_le]
      constructor <;> linarith [hA.g_nonneg y hy θ i, hA.g_le_one y hy θ i, hA.g_nonneg y hy θ' i, hA.g_le_one y hy θ' i]
  have hle : ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖ ≤ dist θ θ' := by
    rw [hρ θ θ']; exact le_csSup hbdd ⟨x, hx, rfl⟩
  rw [Prod.norm_def, max_le_iff] at hle
  refine ⟨by simpa [Real.norm_eq_abs] using hle.1, fun i => ?_⟩
  have hi := (norm_le_pi_norm (M.g x θ - M.g x θ') i).trans hle.2
  simpa [Real.norm_eq_abs] using hi

private lemma secondCountable_of_distEqRho {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    SecondCountableTopology Θ := by
  have : CompactSpace M.X := isCompact_iff_compactSpace.mp hA.isCompact_X
  let Φ : Θ → C(M.X, ℝ × (Fin m → ℝ)) := fun θ =>
    ⟨fun x => (M.f x.1 θ, M.g x.1 θ),
      ((hA.continuousOn_f θ).domRestrict).prodMk (continuous_pi fun i => (hA.continuousOn_g θ i).domRestrict)⟩
  have hIso : Isometry Φ := by
    rw [isometry_iff_dist_eq]; intro θ θ'
    rw [ContinuousMap.dist_eq_iSup, hρ θ θ']
    have hEq : Set.range (fun x : M.X => dist (Φ θ x) (Φ θ' x)) =
        (fun x => ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖) '' M.X := by
      ext r; constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, by dsimp only; rw [dist_eq_norm]; rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, by dsimp only; rw [dist_eq_norm]; rfl⟩
    rw [← hEq, sSup_range]
  exact hIso.isUniformInducing.isInducing.secondCountableTopology

private lemma continuous_f_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    Continuous (fun z : M.X × Θ => M.f z.1.1 z.2) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hA.continuousOn_f θ) x hx (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.f y θ - M.f x θ| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.f y θ' - M.f y θ| < ε / 2 :=
    lt_of_le_of_lt (dist_f_g_le M hA hρ hy θ' θ).1 (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.f y θ' - M.f x θ| = |(M.f y θ' - M.f y θ) + (M.f y θ - M.f x θ)| := by ring_nf
    _ ≤ |M.f y θ' - M.f y θ| + |M.f y θ - M.f x θ| := abs_add_le _ _
    _ < ε := by linarith

private lemma continuous_g_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (i : Fin m) :
    Continuous (fun z : M.X × Θ => M.g z.1.1 z.2 i) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hA.continuousOn_g θ i) x hx (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.g y θ i - M.g x θ i| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.g y θ' i - M.g y θ i| < ε / 2 :=
    lt_of_le_of_lt ((dist_f_g_le M hA hρ hy θ' θ).2 i) (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.g y θ' i - M.g x θ i| = |(M.g y θ' i - M.g y θ i) + (M.g y θ i - M.g x θ i)| := by ring_nf
    _ ≤ |M.g y θ' i - M.g y θ i| + |M.g y θ i - M.g x θ i| := abs_add_le _ _
    _ < ε := by linarith

private def offlineFeas {k m T : ℕ} {Θ : Type*} (M : Model k m Θ) (c : Fin m → ℝ)
    (H : Fin T → Θ) : Set (Fin T → Fin k → ℝ) :=
  {x | (∀ t, x t ∈ M.X) ∧ ∀ i, ∑ t, M.g (x t) (H t) i ≤ c i}

private lemma isCompact_offlineFeas {k m T : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (c : Fin m → ℝ) (H : Fin T → Θ) :
    IsCompact (offlineFeas M c H) := by
  have hcomp_prod : IsCompact (Set.univ.pi fun _ : Fin T => M.X) :=
    isCompact_univ_pi fun _ => hA.isCompact_X
  have hcl : ∀ i : Fin m, IsClosed ((Set.univ.pi fun _ : Fin T => M.X) ∩
      {x : Fin T → Fin k → ℝ | ∑ t, M.g (x t) (H t) i ≤ c i}) := fun i => by
    have hcont : ContinuousOn (fun x : Fin T → Fin k → ℝ => ∑ t, M.g (x t) (H t) i)
        (Set.univ.pi fun _ : Fin T => M.X) :=
      continuousOn_finsetSum _ fun t _ =>
        (hA.continuousOn_g (H t) i).comp (continuous_apply t).continuousOn (fun x hx => hx t (Set.mem_univ t))
    exact hcont.preimage_isClosed_of_isClosed hcomp_prod.isClosed isClosed_Iic
  have hEq : offlineFeas M c H = (Set.univ.pi fun _ : Fin T => M.X) ∩
      ⋂ i : Fin m, ((Set.univ.pi fun _ : Fin T => M.X) ∩
        {x : Fin T → Fin k → ℝ | ∑ t, M.g (x t) (H t) i ≤ c i}) := by
    ext x; simp only [offlineFeas, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_univ_pi]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i => ⟨h1, h2 i⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun i => (h2 i).2⟩⟩
  rw [hEq]
  exact hcomp_prod.inter_right (isClosed_iInter hcl)

private lemma isClosed_nonempty_offlineFeas_inter {k m T : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (c : Fin m → ℝ)
    {C : Set (Fin T → Fin k → ℝ)} (hC : IsClosed C) :
    IsClosed {H : Fin T → Θ | (offlineFeas M c H ∩ C).Nonempty} := by
  rw [← isSeqClosed_iff_isClosed]
  intro Hn H hHn htend
  choose xn hxn_feas hxn_C using hHn
  have hcomp_prod : IsCompact (Set.univ.pi fun _ : Fin T => M.X) :=
    isCompact_univ_pi fun _ => hA.isCompact_X
  obtain ⟨x, hx_prod, φ, hφ_mono, hx_tend⟩ :=
    hcomp_prod.tendsto_subseq (fun n t _ => (hxn_feas n).1 t)
  have hx_mem : ∀ t, x t ∈ M.X := fun t => hx_prod t (Set.mem_univ t)
  have hH_sub : Tendsto (fun n => Hn (φ n)) atTop (𝓝 H) := htend.comp hφ_mono.tendsto_atTop
  have hpair_tend : ∀ t : Fin T,
      Tendsto (fun n => ((⟨xn (φ n) t, (hxn_feas (φ n)).1 t⟩ : M.X), Hn (φ n) t))
        atTop (𝓝 ((⟨x t, hx_mem t⟩ : M.X), H t)) := fun t => by
    refine Tendsto.prodMk_nhds ?_ ((continuous_apply t).continuousAt.tendsto.comp hH_sub)
    rw [tendsto_subtype_rng]; exact (continuous_apply t).continuousAt.tendsto.comp hx_tend
  have hxg : ∀ i : Fin m, ∑ t, M.g (x t) (H t) i ≤ c i := fun i => by
    have hgtend : Tendsto (fun n => ∑ t, M.g (xn (φ n) t) (Hn (φ n) t) i)
        atTop (𝓝 (∑ t, M.g (x t) (H t) i)) :=
      tendsto_finsetSum _ fun t _ =>
        (continuous_g_comp M hA hρ i).continuousAt.tendsto.comp (hpair_tend t)
    exact le_of_tendsto hgtend (Eventually.of_forall fun n => (hxn_feas (φ n)).2 i)
  exact ⟨x, ⟨hx_mem, hxg⟩, hC.isSeqClosed (fun n => hxn_C (φ n)) hx_tend⟩

private lemma measurable_sSup_offlineFeas_inter {k m T : ℕ} {Θ : Type*} [MetricSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (c : Fin m → ℝ)
    {C : Set (Fin T → Fin k → ℝ)} (hC : IsClosed C) :
    Measurable fun H : Fin T → Θ =>
      sSup ((fun x => ∑ t, M.f (x t) (H t)) '' (offlineFeas M c H ∩ C)) := by
  have : SecondCountableTopology Θ := secondCountable_of_distEqRho M hA hρ
  have : OpensMeasurableSpace (Fin T → Θ) := inferInstance
  set S_ne : Set (Fin T → Θ) := {H | (offlineFeas M c H ∩ C).Nonempty}
  have hSne_cl : IsClosed S_ne := isClosed_nonempty_offlineFeas_inter M hA hρ c hC
  have hsuper_cl : ∀ a : ℝ, IsClosed (S_ne ∩ {H | a ≤ sSup ((fun x => ∑ t, M.f (x t) (H t)) '' (offlineFeas M c H ∩ C))}) := by
    intro a
    rw [← isSeqClosed_iff_isClosed]
    intro Hn H hHn htend
    have hopt_n : ∀ n, ∃ x ∈ offlineFeas M c (Hn n) ∩ C, a ≤ ∑ t, M.f (x t) (Hn n t) := by
      intro n
      have hcomp_n : IsCompact (offlineFeas M c (Hn n) ∩ C) :=
        (isCompact_offlineFeas M hA c (Hn n)).inter_right hC
      have hcont_n : ContinuousOn (fun x : Fin T → Fin k → ℝ => ∑ t, M.f (x t) (Hn n t))
          (offlineFeas M c (Hn n) ∩ C) :=
        continuousOn_finsetSum _ fun t _ =>
          (hA.continuousOn_f (Hn n t)).comp (continuous_apply t).continuousOn (fun x hx => hx.1.1 t)
      obtain ⟨x₀, hx₀, hx₀max⟩ := hcomp_n.exists_isMaxOn (hHn n).1 hcont_n
      refine ⟨x₀, hx₀, (hHn n).2.trans (csSup_le ((hHn n).1.image _) ?_)⟩
      rintro _ ⟨x, hx, rfl⟩; exact hx₀max hx
    choose xn hxn_mem hxn_f using hopt_n
    have hcomp_prod : IsCompact (Set.univ.pi fun _ : Fin T => M.X) :=
      isCompact_univ_pi fun _ => hA.isCompact_X
    obtain ⟨x, hx_prod, φ, hφ_mono, hx_tend⟩ :=
      hcomp_prod.tendsto_subseq (fun n t _ => (hxn_mem n).1.1 t)
    have hx_mem : ∀ t, x t ∈ M.X := fun t => hx_prod t (Set.mem_univ t)
    have hH_sub : Tendsto (fun n => Hn (φ n)) atTop (𝓝 H) := htend.comp hφ_mono.tendsto_atTop
    have hpair_tend : ∀ t : Fin T,
        Tendsto (fun n => ((⟨xn (φ n) t, (hxn_mem (φ n)).1.1 t⟩ : M.X), Hn (φ n) t))
          atTop (𝓝 ((⟨x t, hx_mem t⟩ : M.X), H t)) := fun t => by
      refine Tendsto.prodMk_nhds ?_ ((continuous_apply t).continuousAt.tendsto.comp hH_sub)
      rw [tendsto_subtype_rng]; exact (continuous_apply t).continuousAt.tendsto.comp hx_tend
    have hxg : ∀ i : Fin m, ∑ t, M.g (x t) (H t) i ≤ c i := fun i => by
      have hgtend : Tendsto (fun n => ∑ t, M.g (xn (φ n) t) (Hn (φ n) t) i)
          atTop (𝓝 (∑ t, M.g (x t) (H t) i)) :=
        tendsto_finsetSum _ fun t _ =>
          (continuous_g_comp M hA hρ i).continuousAt.tendsto.comp (hpair_tend t)
      exact le_of_tendsto hgtend (Eventually.of_forall fun n => (hxn_mem (φ n)).1.2 i)
    have hxC : x ∈ C := hC.isSeqClosed (fun n => (hxn_mem (φ n)).2) hx_tend
    have hxf : a ≤ ∑ t, M.f (x t) (H t) := by
      have hftend : Tendsto (fun n => ∑ t, M.f (xn (φ n) t) (Hn (φ n) t))
          atTop (𝓝 (∑ t, M.f (x t) (H t))) :=
        tendsto_finsetSum _ fun t _ =>
          (continuous_f_comp M hA hρ).continuousAt.tendsto.comp (hpair_tend t)
      exact ge_of_tendsto hftend (Eventually.of_forall fun n => hxn_f (φ n))
    have hbdd : BddAbove ((fun y : Fin T → Fin k → ℝ => ∑ t, M.f (y t) (H t)) '' (offlineFeas M c H ∩ C)) := by
      refine ⟨(T : ℝ), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      calc ∑ t : Fin T, M.f (y t) (H t) ≤ ∑ _t : Fin T, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => (abs_le.mp (hA.abs_f_le (y t) (hy.1.1 t) (H t))).2
        _ = (T : ℝ) := by simp
    exact ⟨⟨x, ⟨hx_mem, hxg⟩, hxC⟩, hxf.trans (le_csSup hbdd ⟨x, ⟨⟨hx_mem, hxg⟩, hxC⟩, rfl⟩)⟩
  refine measurable_of_Ici fun a => ?_
  have hpre : (fun H : Fin T → Θ => sSup ((fun x => ∑ t, M.f (x t) (H t)) '' (offlineFeas M c H ∩ C))) ⁻¹' Set.Ici a =
      (S_ne ∩ {H | a ≤ sSup ((fun x => ∑ t, M.f (x t) (H t)) '' (offlineFeas M c H ∩ C))}) ∪
      (if a ≤ 0 then S_neᶜ else ∅) := by
    ext H
    by_cases hne : H ∈ S_ne
    · simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_ofPred_eq, hne, true_and]
      split_ifs <;> simp [hne]
    · have hemp : offlineFeas M c H ∩ C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp only [mem_preimage, mem_Ici, hemp, Set.image_empty, Real.sSup_empty, mem_union,
        mem_inter_iff, hne, false_and, false_or]
      split_ifs with ha0
      · simp [ha0, hne]
      · simp [ha0]
  rw [hpre]
  refine (hsuper_cl a).measurableSet.union ?_
  split_ifs
  · exact hSne_cl.measurableSet.compl
  · exact MeasurableSet.empty

private lemma exists_measurable_offline_opt {k m T : ℕ} {Θ : Type*} [MetricSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (c : Fin m → ℝ) (hc : 0 ≤ c) :
    ∃ xs : (Fin T → Θ) → Fin T → Fin k → ℝ,
      Measurable xs ∧
      ∀ H : Fin T → Θ, (∀ t, xs H t ∈ M.X) ∧ (∀ i, ∑ t, M.g (xs H t) (H t) i ≤ c i) ∧
        offlineValue M c H = ∑ t, M.f (xs H t) (H t) := by
  let e : Fin T × Fin k ≃ Fin (T * k) := finProdFinEquiv
  let flat : (Fin T → Fin k → ℝ) ≃ₜ (Fin (T * k) → ℝ) :=
    { toFun := fun x j => x (e.symm j).1 (e.symm j).2
      invFun := fun z t i => z (e (t, i))
      left_inv := fun x => by ext t i; simp
      right_inv := fun z => by ext j; simp
      continuous_toFun := continuous_pi fun j =>
        (continuous_apply (e.symm j).2).comp (continuous_apply (e.symm j).1)
      continuous_invFun := continuous_pi fun t => continuous_pi fun i => continuous_apply (e (t, i)) }
  obtain ⟨r, hr⟩ := hA.isCompact_X.isBounded.subset_closedBall (0 : Fin k → ℝ)
  set R : ℝ := max r 0
  have hR_pos : 0 ≤ R := le_max_right r 0
  have hX_box : ∀ x ∈ M.X, ∀ j : Fin k, x j ∈ Set.Icc (-R) R := fun x hx j => by
    have hnorm : ‖x‖ ≤ R := by
      have h := (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0))) hx
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x j).trans hnorm)
  let F : (Fin T → Θ) → Set (Fin (T * k) → ℝ) := fun H => flat '' offlineFeas M c H
  let u : (Fin (T * k) → ℝ) → (Fin T → Θ) → ℝ := fun z H => ∑ t, M.f (flat.symm z t) (H t)
  have hF_ne : ∀ H, (F H).Nonempty := fun H =>
    ⟨flat 0, 0, ⟨fun _ => hA.zero_mem, fun i => by simp [hA.g_zero]; exact hc i⟩, rfl⟩
  have hF_comp : ∀ H, IsCompact (F H) := fun H =>
    (isCompact_offlineFeas M hA c H).image flat.continuous
  have hF_box : ∀ H, ∀ z ∈ F H, ∀ j : Fin (T * k), z j ∈ Icc (-R) R := by
    rintro H _ ⟨x, hx, rfl⟩ j
    change x (e.symm j).1 (e.symm j).2 ∈ Icc (-R) R
    exact hX_box (x (e.symm j).1) (hx.1 _) (e.symm j).2
  have hu_cont : ∀ H, ContinuousOn (fun z => u z H) (F H) := fun H => by
    have hcont_orig : ContinuousOn (fun x : Fin T → Fin k → ℝ => ∑ t, M.f (x t) (H t)) (offlineFeas M c H) :=
      continuousOn_finsetSum _ fun t _ =>
        (hA.continuousOn_f (H t)).comp (continuous_apply t).continuousOn fun x hx => hx.1 t
    exact hcont_orig.comp flat.symm.continuous.continuousOn fun z hz => by
      rcases hz with ⟨x, hx, rfl⟩; simpa using hx
  have hF_inter : ∀ (a b : Fin (T * k) → ℝ) (H : Fin T → Θ),
      F H ∩ (Set.univ.pi fun j => Icc (a j) (b j)) =
        flat '' (offlineFeas M c H ∩ flat ⁻¹' (Set.univ.pi fun j => Icc (a j) (b j))) := fun a b H => by
    ext z; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩; exact ⟨x, ⟨hx, hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hz⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hz⟩
  have hbox_cl : ∀ (a b : Fin (T * k) → ℝ),
      IsClosed (flat ⁻¹' (Set.univ.pi fun j => Icc (a j) (b j))) := fun a b =>
    (isClosed_set_pi fun _ _ => isClosed_Icc).preimage flat.continuous
  have hmeas_ne : ∀ (a b : Fin (T * k) → ℝ),
      MeasurableSet {H | (F H ∩ Set.univ.pi fun j => Icc (a j) (b j)).Nonempty} := fun a b => by
    have : SecondCountableTopology Θ := secondCountable_of_distEqRho M hA hρ
    have : OpensMeasurableSpace (Fin T → Θ) := inferInstance
    have hEq : {H | (F H ∩ Set.univ.pi fun j => Icc (a j) (b j)).Nonempty} =
        {H | (offlineFeas M c H ∩ flat ⁻¹' (Set.univ.pi fun j => Icc (a j) (b j))).Nonempty} := by
      ext H; simp only [mem_ofPred_eq]; rw [hF_inter, Set.image_nonempty]
    rw [hEq]
    exact (isClosed_nonempty_offlineFeas_inter M hA hρ c (hbox_cl a b)).measurableSet
  have hmeas_val : ∀ (a b : Fin (T * k) → ℝ),
      Measurable fun H => sSup ((fun z => u z H) '' (F H ∩ Set.univ.pi fun j => Icc (a j) (b j))) := fun a b => by
    have hEq : (fun H => sSup ((fun z => u z H) '' (F H ∩ Set.univ.pi fun j => Icc (a j) (b j)))) =
        fun H => sSup ((fun x => ∑ t, M.f (x t) (H t)) ''
          (offlineFeas M c H ∩ flat ⁻¹' (Set.univ.pi fun j => Icc (a j) (b j)))) := by
      ext H
      rw [hF_inter, ← Set.image_comp]
      congr 1; ext x; simp [u]
    rw [hEq]
    exact measurable_sSup_offlineFeas_inter M hA hρ c (hbox_cl a b)
  obtain ⟨s, hs_meas, hs_opt⟩ := exists_measurable_argmax_compact_box hR_pos
    hF_ne hF_comp hF_box hu_cont hmeas_ne hmeas_val
  refine ⟨fun H => flat.symm (s H), flat.symm.continuous.measurable.comp hs_meas, fun H => ?_⟩
  obtain ⟨⟨x₀, hx₀, hx₀_eq⟩, hmax⟩ := hs_opt H
  have hfeas : flat.symm (s H) ∈ offlineFeas M c H := by rw [← hx₀_eq]; simpa using hx₀
  refine ⟨hfeas.1, hfeas.2, ?_⟩
  unfold offlineValue
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, 0, fun _ => hA.zero_mem, fun i => by simp [hA.g_zero]; exact hc i, rfl⟩ ?_
    rintro _ ⟨x, hxX, hxg, rfl⟩
    simpa [u] using hmax (flat x) ⟨x, ⟨hxX, hxg⟩, rfl⟩
  · have hbdd : BddAbove {v | ∃ y : Fin T → Fin k → ℝ, (∀ t, y t ∈ M.X) ∧
        (∀ i, ∑ t, M.g (y t) (H t) i ≤ c i) ∧ v = ∑ t, M.f (y t) (H t)} := by
      refine ⟨(T : ℝ), ?_⟩
      rintro _ ⟨y, hyX, _, rfl⟩
      calc ∑ t : Fin T, M.f (y t) (H t) ≤ ∑ _t : Fin T, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => (abs_le.mp (hA.abs_f_le (y t) (hyX t) (H t))).2
        _ = (T : ℝ) := by simp
    exact le_csSup hbdd ⟨flat.symm (s H), hfeas.1, hfeas.2, rfl⟩

private lemma map_update_pi {T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] (t : Fin T) :
    ((Measure.pi P).prod (P t)).map (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) =
      Measure.pi P := by
  have hmeas_upd : Measurable (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases hjt : j = t
    · subst hjt; have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 j z.2 j) = Prod.snd := by ext z; simp
      rw [this]; exact measurable_snd
    · have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2 j) = fun z => z.1 j := by
        ext z; simp [Function.update_of_ne hjt]
      rw [this]; exact (measurable_pi_apply j).comp measurable_fst
  symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas_upd (MeasurableSet.univ_pi hs)]
  let s' : Fin T → Set Θ := Function.update s t Set.univ
  have hpre : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s') ×ˢ (s t) := by
    ext ⟨H, θ⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]; constructor
    · intro h; refine ⟨fun j => ?_, by simpa using h t⟩
      by_cases hjt : j = t
      · subst hjt; simp [s']
      · simp only [s', Function.update_of_ne hjt]; simpa [Function.update_of_ne hjt] using h j
    · rintro ⟨h1, h2⟩ j; by_cases hjt : j = t
      · subst hjt; simpa using h2
      · rw [Function.update_of_ne hjt]; simpa [s', Function.update_of_ne hjt] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun j => P j (s' j)) (Finset.mem_univ t),
      ← Finset.mul_prod_erase Finset.univ (fun j => P j (s j)) (Finset.mem_univ t)]
  have hst : P t (s' t) = 1 := by simp [s']
  rw [hst, one_mul, mul_comm]; congr 1
  refine Finset.prod_congr rfl fun j hj => by simp [s', Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma integral_pi_eq_integral_theta_H {T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] (t : Fin T)
    {F : (Fin T → Θ) → ℝ} (hF : Integrable F (Measure.pi P)) :
    ∫ H, F H ∂Measure.pi P = ∫ θ, (∫ H, F (Function.update H t θ) ∂Measure.pi P) ∂P t := by
  have hmeas_upd : Measurable (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases hjt : j = t
    · subst hjt; have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 j z.2 j) = Prod.snd := by ext z; simp
      rw [this]; exact measurable_snd
    · have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2 j) = fun z => z.1 j := by
        ext z; simp [Function.update_of_ne hjt]
      rw [this]; exact (measurable_pi_apply j).comp measurable_fst
  have hmap := map_update_pi P t
  have hF_aesm : AEStronglyMeasurable F
      (((Measure.pi P).prod (P t)).map (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2)) := by
    rw [hmap]; exact hF.aestronglyMeasurable
  have hF_comp : Integrable (fun z : (Fin T → Θ) × Θ => F (Function.update z.1 t z.2))
      ((Measure.pi P).prod (P t)) := by
    have hF' : Integrable F (((Measure.pi P).prod (P t)).map (fun z => Function.update z.1 t z.2)) := by
      rw [hmap]; exact hF
    exact (integrable_map_measure hF_aesm hmeas_upd.aemeasurable).mp hF'
  calc ∫ H, F H ∂Measure.pi P
      = ∫ H, F H ∂(((Measure.pi P).prod (P t)).map (fun z => Function.update z.1 t z.2)) := by rw [hmap]
    _ = ∫ z, F (Function.update z.1 t z.2) ∂((Measure.pi P).prod (P t)) :=
        integral_map hmeas_upd.aemeasurable hF_aesm
    _ = ∫ θ, (∫ H, F (Function.update H t θ) ∂Measure.pi P) ∂P t :=
        integral_prod_symm _ hF_comp

end OnlineWassPortLem1

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hρ : DistEqRho M) (_hT : 0 < T)
    (c : Fin m → ℝ) (hc : 0 ≤ c)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] :
    ∫ H, offlineValue M c H ∂Measure.pi P ≤ fluidValue M c P := by
  have : SecondCountableTopology Θ := OnlineWassPortLem1.secondCountable_of_distEqRho M hA.toAssumption1ab hρ
  obtain ⟨xs, hxs_meas, hxs_opt⟩ :=
    OnlineWassPortLem1.exists_measurable_offline_opt M hA.toAssumption1ab hρ c hc
  obtain ⟨r, hr⟩ := hA.isCompact_X.isBounded.subset_closedBall (0 : Fin k → ℝ)
  set R : ℝ := max r 0
  have hX_norm : ∀ x ∈ M.X, ‖x‖ ≤ R := fun x hx => by
    have h := (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0))) hx
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  have hmeas_upd : ∀ t : Fin T, Measurable (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) := fun t => by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases hjt : j = t
    · subst hjt; have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 j z.2 j) = Prod.snd := by ext z; simp
      rw [this]; exact measurable_snd
    · have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2 j) = fun z => z.1 j := by
        ext z; simp [Function.update_of_ne hjt]
      rw [this]; exact (measurable_pi_apply j).comp measurable_fst
  let xbar : Fin T → Θ → Fin k → ℝ := fun t θ =>
    ∫ H, xs (Function.update H t θ) t ∂Measure.pi P
  have hxbar_meas : ∀ t : Fin T, Measurable (xbar t) := fun t => by
    have hjoint : Measurable (fun z : (Fin T → Θ) × Θ => xs (Function.update z.1 t z.2) t) :=
      ((measurable_pi_apply t).comp hxs_meas).comp (hmeas_upd t)
    exact hjoint.stronglyMeasurable.integral_prod_left.measurable
  have hint_xs_upd : ∀ (t : Fin T) (θ : Θ),
      Integrable (fun H : Fin T → Θ => xs (Function.update H t θ) t) (Measure.pi P) := fun t θ => by
    have hm : Measurable (fun H : Fin T → Θ => xs (Function.update H t θ) t) :=
      ((measurable_pi_apply t).comp hxs_meas).comp ((hmeas_upd t).comp (measurable_id.prodMk measurable_const))
    exact Integrable.of_bound hm.aestronglyMeasurable R
      (Eventually.of_forall fun H => hX_norm _ ((hxs_opt _).1 t))
  have hxbar_mem : ∀ (t : Fin T) (θ : Θ), xbar t θ ∈ M.X := fun t θ =>
    hA.convex_X.integral_mem hA.isCompact_X.isClosed
      (Eventually.of_forall fun H => (hxs_opt _).1 t) (hint_xs_upd t θ)
  have hint_f_H : ∀ t : Fin T, Integrable (fun H : Fin T → Θ => M.f (xs H t) (H t)) (Measure.pi P) := fun t => by
    have hpair : Measurable (fun H : Fin T → Θ => ((⟨xs H t, (hxs_opt H).1 t⟩ : M.X), H t)) :=
      (((measurable_pi_apply t).comp hxs_meas).subtype_mk).prodMk (measurable_pi_apply t)
    exact Integrable.of_bound
      ((OnlineWassPortLem1.continuous_f_comp M hA.toAssumption1ab hρ).measurable.comp hpair).aestronglyMeasurable 1
      (Eventually.of_forall fun H => by rw [Real.norm_eq_abs]; exact hA.abs_f_le _ ((hxs_opt H).1 t) _)
  have hint_g_H : ∀ (t : Fin T) (i : Fin m),
      Integrable (fun H : Fin T → Θ => M.g (xs H t) (H t) i) (Measure.pi P) := fun t i => by
    have hpair : Measurable (fun H : Fin T → Θ => ((⟨xs H t, (hxs_opt H).1 t⟩ : M.X), H t)) :=
      (((measurable_pi_apply t).comp hxs_meas).subtype_mk).prodMk (measurable_pi_apply t)
    exact Integrable.of_bound
      ((OnlineWassPortLem1.continuous_g_comp M hA.toAssumption1ab hρ i).measurable.comp hpair).aestronglyMeasurable 1
      (Eventually.of_forall fun H => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hA.g_nonneg _ ((hxs_opt H).1 t) _ i)]
        exact hA.g_le_one _ ((hxs_opt H).1 t) _ i)
  have hint_f_xbar : ∀ t : Fin T, Integrable (fun θ => M.f (xbar t θ) θ) (P t) := fun t => by
    have hpair : Measurable (fun θ : Θ => ((⟨xbar t θ, hxbar_mem t θ⟩ : M.X), θ)) :=
      ((hxbar_meas t).subtype_mk).prodMk measurable_id
    exact Integrable.of_bound
      ((OnlineWassPortLem1.continuous_f_comp M hA.toAssumption1ab hρ).measurable.comp hpair).aestronglyMeasurable 1
      (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hA.abs_f_le _ (hxbar_mem t θ) θ)
  have hint_g_xbar : ∀ (t : Fin T) (i : Fin m), Integrable (fun θ => M.g (xbar t θ) θ i) (P t) := fun t i => by
    have hpair : Measurable (fun θ : Θ => ((⟨xbar t θ, hxbar_mem t θ⟩ : M.X), θ)) :=
      ((hxbar_meas t).subtype_mk).prodMk measurable_id
    exact Integrable.of_bound
      ((OnlineWassPortLem1.continuous_g_comp M hA.toAssumption1ab hρ i).measurable.comp hpair).aestronglyMeasurable 1
      (Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hA.g_nonneg _ (hxbar_mem t θ) θ i)]
        exact hA.g_le_one _ (hxbar_mem t θ) θ i)
  -- Jensen for `g_i` gives fluid budget feasibility.
  have hxbar_bud : ∀ i : Fin m, ∑ t : Fin T, ∫ θ, M.g (xbar t θ) θ i ∂P t ≤ c i := fun i => by
    have hper_t : ∀ t : Fin T, ∫ θ, M.g (xbar t θ) θ i ∂P t ≤ ∫ H, M.g (xs H t) (H t) i ∂Measure.pi P := by
      intro t
      rw [OnlineWassPortLem1.integral_pi_eq_integral_theta_H P t (hint_g_H t i)]
      have hmap := OnlineWassPortLem1.map_update_pi P t
      have hcomp_int : Integrable (fun z : (Fin T → Θ) × Θ =>
          M.g (xs (Function.update z.1 t z.2) t) (Function.update z.1 t z.2 t) i) ((Measure.pi P).prod (P t)) := by
        have h := hint_g_H t i
        have h' : Integrable (fun H => M.g (xs H t) (H t) i)
            (((Measure.pi P).prod (P t)).map (fun z => Function.update z.1 t z.2)) := by rw [hmap]; exact h
        exact (integrable_map_measure h'.aestronglyMeasurable (hmeas_upd t).aemeasurable).mp h'
      refine integral_mono (hint_g_xbar t i) hcomp_int.integral_prod_right fun θ => ?_
      simp only [Function.update_self]
      have hgi : Integrable ((fun x => M.g x θ i) ∘ fun H => xs (Function.update H t θ) t) (Measure.pi P) := by
        have hm : Measurable (fun H : Fin T → Θ => ((⟨xs (Function.update H t θ) t, (hxs_opt _).1 t⟩ : M.X), θ)) :=
          ((((measurable_pi_apply t).comp hxs_meas).comp ((hmeas_upd t).comp (measurable_id.prodMk measurable_const))).subtype_mk).prodMk
            measurable_const
        exact Integrable.of_bound
          ((OnlineWassPortLem1.continuous_g_comp M hA.toAssumption1ab hρ i).measurable.comp hm).aestronglyMeasurable 1
          (Eventually.of_forall fun H => by
            dsimp only [Function.comp_apply]
            rw [Real.norm_eq_abs, abs_of_nonneg (hA.g_nonneg _ ((hxs_opt _).1 t) θ i)]
            exact hA.g_le_one _ ((hxs_opt _).1 t) θ i)
      exact (hA.convexOn_g θ i).map_integral_le (hA.continuousOn_g θ i) hA.isCompact_X.isClosed
        (Eventually.of_forall fun H => (hxs_opt _).1 t) (hint_xs_upd t θ) hgi
    calc ∑ t : Fin T, ∫ θ, M.g (xbar t θ) θ i ∂P t
        ≤ ∑ t : Fin T, ∫ H, M.g (xs H t) (H t) i ∂Measure.pi P := Finset.sum_le_sum fun t _ => hper_t t
      _ = ∫ H, ∑ t : Fin T, M.g (xs H t) (H t) i ∂Measure.pi P :=
          (integral_finsetSum _ fun t _ => hint_g_H t i).symm
      _ ≤ ∫ _H, c i ∂Measure.pi P :=
          integral_mono (integrable_finsetSum _ fun t _ => hint_g_H t i) (integrable_const _)
            fun H => (hxs_opt H).2.1 i
      _ = c i := by simp [integral_const]
  -- Jensen for `f` gives `E[R*_T] ≤ ∑ t, ∫ f(xbar t θ, θ) dP_t`.
  have hobj_le : ∫ H, offlineValue M c H ∂Measure.pi P ≤ ∑ t : Fin T, ∫ θ, M.f (xbar t θ) θ ∂P t := by
    have hoff_eq : (fun H : Fin T → Θ => offlineValue M c H) = fun H => ∑ t, M.f (xs H t) (H t) :=
      funext fun H => (hxs_opt H).2.2
    rw [hoff_eq, integral_finsetSum _ fun t _ => hint_f_H t]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [OnlineWassPortLem1.integral_pi_eq_integral_theta_H P t (hint_f_H t)]
    have hmap := OnlineWassPortLem1.map_update_pi P t
    have hcomp_int : Integrable (fun z : (Fin T → Θ) × Θ =>
        M.f (xs (Function.update z.1 t z.2) t) (Function.update z.1 t z.2 t)) ((Measure.pi P).prod (P t)) := by
      have h := hint_f_H t
      have h' : Integrable (fun H => M.f (xs H t) (H t))
          (((Measure.pi P).prod (P t)).map (fun z => Function.update z.1 t z.2)) := by rw [hmap]; exact h
      exact (integrable_map_measure h'.aestronglyMeasurable (hmeas_upd t).aemeasurable).mp h'
    refine integral_mono hcomp_int.integral_prod_right (hint_f_xbar t) fun θ => ?_
    simp only [Function.update_self]
    have hfi : Integrable ((fun x => M.f x θ) ∘ fun H => xs (Function.update H t θ) t) (Measure.pi P) := by
      have hm : Measurable (fun H : Fin T → Θ => ((⟨xs (Function.update H t θ) t, (hxs_opt _).1 t⟩ : M.X), θ)) :=
        ((((measurable_pi_apply t).comp hxs_meas).comp ((hmeas_upd t).comp (measurable_id.prodMk measurable_const))).subtype_mk).prodMk
          measurable_const
      exact Integrable.of_bound
        ((OnlineWassPortLem1.continuous_f_comp M hA.toAssumption1ab hρ).measurable.comp hm).aestronglyMeasurable 1
        (Eventually.of_forall fun H => by rw [Real.norm_eq_abs]; exact hA.abs_f_le _ ((hxs_opt _).1 t) θ)
    exact (hA.concaveOn_f θ).le_map_integral (hA.continuousOn_f θ) hA.isCompact_X.isClosed
      (Eventually.of_forall fun H => (hxs_opt _).1 t) (hint_xs_upd t θ) hfi
  have hbdd_fluid : BddAbove {v | ∃ x : Fin T → Θ → Fin k → ℝ, (∀ t, Measurable (x t)) ∧
      (∀ t θ, x t θ ∈ M.X) ∧ (∀ i, ∑ t, ∫ θ, M.g (x t θ) θ i ∂P t ≤ c i) ∧
      v = ∑ t, ∫ θ, M.f (x t θ) θ ∂P t} := by
    refine ⟨(T : ℝ), ?_⟩
    rintro _ ⟨x, hx_meas, hx_mem, _, rfl⟩
    calc ∑ t : Fin T, ∫ θ, M.f (x t θ) θ ∂P t
        ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
          have hpair : Measurable (fun θ : Θ => ((⟨x t θ, hx_mem t θ⟩ : M.X), θ)) :=
            ((hx_meas t).subtype_mk).prodMk measurable_id
          have hint_x : Integrable (fun θ => M.f (x t θ) θ) (P t) :=
            Integrable.of_bound
              ((OnlineWassPortLem1.continuous_f_comp M hA.toAssumption1ab hρ).measurable.comp hpair).aestronglyMeasurable 1
              (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hA.abs_f_le _ (hx_mem t θ) θ)
          have hle := integral_mono hint_x (integrable_const (1 : ℝ)) fun θ => (abs_le.mp (hA.abs_f_le _ (hx_mem t θ) θ)).2
          simpa [integral_const] using hle
      _ = (T : ℝ) := by simp
  exact hobj_le.trans (le_csSup hbdd_fluid ⟨xbar, hxbar_meas, hxbar_mem, hxbar_bud, rfl⟩)
