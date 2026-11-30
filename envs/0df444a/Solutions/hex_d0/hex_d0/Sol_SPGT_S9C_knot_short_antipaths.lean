-- Prove2me | solution 1 for SPGT.S9C.knot_short_antipaths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:59:55.908606+00:00
-- url     : https://prove2.me/submissions/9cce912a-059c-47ed-a4ed-792ebbed138b

import Mathlib
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation

import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_fd.hex_d2.Def_SPGT_S9D
import Theorems.hex_64.hex_5b.Thm_StrongPerfectGraph_DoubleSplit_knot_odd_lengths
import Theorems.hex_dd.hex_ab.Thm_SPGT_S58_crst_5_8
import Theorems.hex_e3.hex_23.Thm_SPGT_S58_rung_replace_crst
import Theorems.hex_05.hex_62.Thm_SPGT_S58_threeConn_K4_K33
import Theorems.hex_a5.hex_2d.Thm_SPGT_S9D_knot_appearance
import Theorems.hex_93.hex_5b.Thm_SPGT_S9D_overshadowed_K4
import Theorems.hex_b0.hex_19.Thm_SPGT_S9D_outcome1_enlargement_K4
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit

theorem S9C_ipr {V : Type*} {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega

theorem S9C_getD_mem {V : Type*} (P : List V) (d : V) (t : ℕ) (ht : t < P.length) :
    P.getD t d ∈ P := by
  rw [SPGT.RR.getD_eq_getElem' d ht]; exact List.getElem_mem _

theorem S9C_mem_getD {V : Type*} (P : List V) (d v : V) (hv : v ∈ P) :
    ∃ t, t < P.length ∧ P.getD t d = v := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  exact ⟨t, ht, SPGT.RR.getD_eq_getElem' d ht⟩

theorem S9C_head_getD {V : Type*} (P : List V) (d v : V) (h : P.head? = some v) :
    P.getD 0 d = v := SPGT.RR.getD_of_getElem? (by rwa [← List.head?_eq_getElem?])

theorem S9C_last_getD {V : Type*} (P : List V) (d v : V) (h : P.getLast? = some v) :
    P.getD (P.length - 1) d = v := SPGT.RR.getD_of_getElem? (by rw [← List.getLast?_eq_getElem?]; exact h)

theorem S9C_getD_head_iff {V : Type*} (P : List V) (hnd : P.Nodup) (d : V) (t : ℕ) (ht : t < P.length) :
    P.head? = some (P.getD t d) ↔ t = 0 := by
  rw [SPGT.RR.getD_eq_getElem' d ht, List.head?_eq_getElem?]
  constructor
  · intro h
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact ((hnd.getElem_inj_iff).mp (Option.some.inj h)).symm
  · rintro rfl; rw [List.getElem?_eq_getElem (by omega)]

theorem S9C_getD_last_iff {V : Type*} (P : List V) (hnd : P.Nodup) (d : V) (t : ℕ) (ht : t < P.length) :
    P.getLast? = some (P.getD t d) ↔ t = P.length - 1 := by
  rw [SPGT.RR.getD_eq_getElem' d ht, List.getLast?_eq_getElem?]
  constructor
  · intro h
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact ((hnd.getElem_inj_iff).mp (Option.some.inj h)).symm
  · rintro rfl; rw [List.getElem?_eq_getElem (by omega)]


theorem S9C_hole3 {V : Type*} {H : SimpleGraph V} (hB : ∀ c : List V, IsHole H c → Even c.length)
    (P : List V) (hP : IsInducedPath H P) (u w z : V) (hu : u ∉ P) (hw : w ∉ P) (hz : z ∉ P)
    (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z)
    (hu1 : ∀ v ∈ P, (H.Adj u v ↔ P.head? = some v)) (hw1 : ∀ v ∈ P, (H.Adj w v ↔ P.getLast? = some v))
    (hz1 : ∀ v ∈ P, ¬ H.Adj z v) (hzu : H.Adj z u) (hzw : H.Adj z w) (hnuw : ¬ H.Adj u w) :
    Even (P.length + 3) := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  set k := P.length - 1 with hk
  set p : ℕ → V := fun t => P.getD t u with hpdef
  have hIP : SPGT.RR.IP H p k := SPGT.RR.IP_of_isInducedPath hP u
  have pmem : ∀ t, t ≤ k → p t ∈ P := fun t ht => S9C_getD_mem P u t (by omega)
  have h1 := SPGT.RR.IP.append (SPGT.RR.IP.single H u) hIP
    (fun i j _ hj h => hu (h ▸ pmem j hj))
    (fun i j hi hj => by
      have hi0 : i = 0 := by omega
      subst hi0
      rw [hu1 _ (pmem j hj), S9C_getD_head_iff P hP.2.1 u j (by omega)]
      omega)
  set q := SPGT.RR.app (fun _ => u) 0 p with hq
  have qval : ∀ t, 1 ≤ t → t ≤ k + 1 → q t = p (t - 1) := fun t h1 _ => by
    rw [hq, SPGT.RR.app_gt (by omega)]; congr 1
  have q0 : q 0 = u := by rw [hq, SPGT.RR.app_le (le_refl 0)]
  have h2 := SPGT.RR.IP.append (k := 0 + k + 1) (l := 0) h1 (SPGT.RR.IP.single H w)
    (fun i j hi _ h => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact huw (q0 ▸ h)
      · rw [qval i hi0 (by omega)] at h; exact hw (h ▸ pmem (i - 1) (by omega)))
    (fun i j hi hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [q0]; simp only [hnuw, false_iff]; omega
      · rw [qval i hi0 (by omega), H.adj_comm, hw1 _ (pmem _ (by omega)),
          S9C_getD_last_iff P hP.2.1 u _ (by omega)]
        omega)
  set r := SPGT.RR.app q (0 + k + 1) (fun _ => w) with hr
  have rlow : ∀ t, t ≤ k + 1 → r t = q t := fun t ht => by rw [hr, SPGT.RR.app_le (by omega)]
  have rtop : r (k + 2) = w := by rw [hr, SPGT.RR.app_gt (by omega)]
  have hev := SPGT.RR.apex_even (H := H) (fun L hL => hB L hL) h2 (by omega) z
    (fun t ht h => by
      rcases Nat.lt_or_ge t (k + 2) with h' | h'
      · rw [rlow t (by omega)] at h
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · exact huz (q0 ▸ h).symm
        · rw [qval t ht0 (by omega)] at h; exact hz (h ▸ pmem (t - 1) (by omega))
      · have : t = 0 + k + 1 + 0 + 1 := by omega
        rw [this, show 0 + k + 1 + 0 + 1 = k + 2 by omega, rtop] at h
        exact hwz h.symm)
    (by rw [rlow 0 (by omega), q0]; exact hzu)
    (by rw [show 0 + k + 1 + 0 + 1 = k + 2 by omega, rtop]; exact hzw)
    (fun t ht0 htl => by
      rw [rlow t (by omega), qval t ht0 (by omega)]
      exact hz1 _ (pmem _ (by omega)))
  have : 0 + k + 1 + 0 + 1 = P.length + 1 := by omega
  rw [this] at hev
  rcases hev with ⟨r', hr'⟩
  exact ⟨r' + 1, by omega⟩

namespace SPGT.S9D.K1

variable {V : Type*}

theorem ip_rev {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega

theorem pat_rev {G : SimpleGraph V} {p q : List V} (h : KnotPattern G p q) :
    KnotPattern G p.reverse q.reverse := by
  intro a b x y ha hb hx hy
  rw [List.head?_reverse] at ha hx
  rw [List.getLast?_reverse] at hb hy
  obtain ⟨h1, h2⟩ := h b a y x hb ha hy hx
  refine ⟨fun u hu => ?_, fun w hw => ?_⟩
  · have := h1 u (List.mem_reverse.mp hu); exact ⟨this.2, this.1⟩
  · have := h2 w (List.mem_reverse.mp hw); exact ⟨this.2, this.1⟩
theorem knot_swap {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} (h : IsKnot G P₁ P₂ Q₁ Q₂) :
    IsKnot G P₂.reverse P₁ Q₂ Q₁.reverse := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := h
  refine ⟨ip_rev i2, i1, i4, ip_rev i3, ?_, ?_, ?_, by simpa using l2, l1, l4, by simpa using l3,
    ?_, ?_, ?_, pat_rev k3, k2, by simpa using k1⟩
  · intro v hv; rw [List.mem_reverse] at hv; simp only [List.mem_reverse]
    exact ⟨fun h => (d1 v h).1 hv, (d2 v hv).2, (d2 v hv).1⟩
  · intro v hv; simp only [List.mem_reverse]; exact ⟨(d1 v hv).2.2, (d1 v hv).2.1⟩
  · intro v hv; rw [List.mem_reverse]; exact fun h => d3 v h hv
  · intro u hu v hv; rw [List.mem_reverse] at hu; exact fun h => e1 v hv u hu h.symm
  · intro u hu v hv; rw [List.mem_reverse] at hv; exact (e2 v hv u hu).symm
  · simpa using pat_rev k4

theorem fin4 (u : Fin 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  revert u; decide

theorem memK2 (a₁ b₁ a₂ b₂ : V) (Q₁ Q₂ : List V) (v : V)
    (h : v ∈ knotVerts [b₂, a₂] [a₁, b₁] Q₂ Q₁.reverse) : v ∈ knotVerts [a₁, b₁] [a₂, b₂] Q₁ Q₂ := by
  simp only [knotVerts, Set.mem_ofPred_eq, List.mem_cons, List.mem_nil_iff, List.mem_reverse,
    or_false] at h ⊢; tauto

theorem head_some {Q : List V} (h : Q ≠ []) : ∃ x, Q.head? = some x := by
  cases Q with | nil => exact absurd rfl h | cons a _ => exact ⟨a, rfl⟩

theorem last_some {Q : List V} (h : Q ≠ []) : ∃ x, Q.getLast? = some x :=
  ⟨Q.getLast h, List.getLast?_eq_some_getLast h⟩

theorem ends_ne {Q : List V} (hnd : Q.Nodup) (hl : 2 ≤ Q.length) {x y : V} (hx : Q.head? = some x)
    (hy : Q.getLast? = some y) : x ≠ y := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hy
  intro e
  have := (hnd.getElem_inj_iff (i := 0) (j := Q.length - 1) (hi := by omega) (hj := by omega)).mp
    (by rw [Option.some.inj hx, Option.some.inj hy, e])
  omega
theorem NS_iff {G : SimpleGraph V} {R : Fin 4 → Fin 4 → List V}
    (hR : SPGT.IsAppearance (⊤ : SimpleGraph (Fin 4)) G R) {u v : Fin 4} (huv : u ≠ v) (z : V) :
    z ∈ SPGT.appN (⊤ : SimpleGraph (Fin 4)) R u ∩ SPGT.appS R u v ↔ (R u v).head? = some z := by
  constructor
  · rintro ⟨⟨w, huw, hw⟩, hz⟩
    by_cases hwv : w = v
    · subst hwv; exact hw
    · exfalso
      refine hR.2.1 u w u v huw ((SimpleGraph.top_adj u v).mpr huv) ?_ z (List.mem_of_mem_head? hw) hz
      intro e; rw [Sym2.eq_iff] at e; rcases e with ⟨_, e⟩ | ⟨e, _⟩
      · exact hwv e
      · exact huv e
  · intro h
    exact ⟨⟨v, (SimpleGraph.top_adj u v).mpr huv, h⟩, List.mem_of_mem_head? h⟩

theorem sat_iff {G : SimpleGraph V} {R : Fin 4 → Fin 4 → List V}
    (hR : SPGT.IsAppearance (⊤ : SimpleGraph (Fin 4)) G R) (X : Set V) :
    SPGT.Saturates (⊤ : SimpleGraph (Fin 4)) (SPGT.appS R) (SPGT.appN (⊤ : SimpleGraph (Fin 4)) R) X ↔
      ∀ u, (SPGT.appN (⊤ : SimpleGraph (Fin 4)) R u \ X).Subsingleton := by
  constructor
  · intro hs u y ⟨⟨v, huv, hv⟩, hyX⟩ z ⟨⟨w, huw, hw⟩, hzX⟩
    have hvw : v = w := hs u v w huv huw
      (fun hsub => hyX (hsub ((NS_iff hR huv y).mpr hv)))
      (fun hsub => hzX (hsub ((NS_iff hR huw z).mpr hw)))
    subst hvw
    rw [hv] at hw; exact Option.some.inj hw
  · intro hs u v w huv huw hv hw
    rw [Set.not_subset] at hv hw
    obtain ⟨y, hy, hyX⟩ := hv
    obtain ⟨z, hz, hzX⟩ := hw
    have hy' := (NS_iff hR huv y).mp hy
    have hz' := (NS_iff hR huw z).mp hz
    have hyz : y = z := hs u (Set.mem_sdiff_of_mem hy.1 hyX) (Set.mem_sdiff_of_mem hz.1 hzX)
    subst hyz
    by_contra hvw
    refine hR.2.1 u v u w huv huw ?_ y (List.mem_of_mem_head? hy') (List.mem_of_mem_head? hz')
    intro e; rw [Sym2.eq_iff] at e; rcases e with ⟨_, e⟩ | ⟨e, _⟩
    · exact hvw e
    · exact (SimpleGraph.top_adj u w).mp huw e


theorem GP {G : SimpleGraph V} {A B : List V} {x y x' y' a b : V} {F : Set V}
    (hK : IsKnot G A B [x, y] [x', y']) (hev : Even A.length)
    (ha : A.head? = some a) (hb : A.getLast? = some b)
    (AV N1 N2 : Set V) (hAV : ∀ v, v ∈ AV ↔ (v ∈ A ∨ v ∈ B ∨ v ∈ [x, y] ∨ v ∈ [x', y']))
    (hN1 : ∀ v, v ∈ N1 ↔ (v = a ∨ v = x ∨ v = x')) (hN2 : ∀ v, v ∈ N2 ↔ (v = b ∨ v = y ∨ v = y'))
    (P : List V) (hP : IsInducedPath G P) (hPF : ∀ z ∈ P, z ∈ F) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (hcase : ((∀ v ∈ N1, v ≠ a → G.Adj p₁ v) ∧
              (∃ v ∈ A, v ≠ a ∧ G.Adj p₂ v) ∧
              ∀ z ∈ P, ∀ v ∈ AV, v ≠ a → G.Adj z v →
                (z = p₁ ∧ v ∈ N1) ∨ (z = p₂ ∧ v ∈ A)) ∨
           ((∀ v ∈ N1, v ≠ a → G.Adj p₁ v) ∧
              (∀ v ∈ N2, v ≠ b → G.Adj p₂ v) ∧
              (∀ z ∈ P, ∀ v ∈ AV, G.Adj z v →
                (z = p₁ ∧ v ∈ N1) ∨ (z = p₂ ∧ v ∈ N2)) ∧
              P.length % 2 = A.length % 2) ∨
           (p₁ = p₂ ∧ (∀ v, v ∈ N1 ∨ v ∈ N2 → v ≠ a → v ≠ b → G.Adj p₁ v) ∧
              (∀ v ∈ AV, G.Adj p₁ v → v ∈ N1 ∨ v ∈ N2 ∨ v ∈ A) ∧
              Even (A.length - 1)) ∨
           (a = b ∧ (∀ v ∈ N1, v ≠ a → G.Adj p₁ v) ∧
              (∀ v ∈ N2, v ≠ b → G.Adj p₂ v) ∧
              (∀ z ∈ P, ∀ v ∈ AV, v ≠ a → G.Adj z v →
                (z = p₁ ∧ v ∈ N1) ∨ (z = p₂ ∧ v ∈ N2)) ∧
              Even (P.length - 1))) :
    KnotOutcome2 G A B [x, y] [x', y'] F ∨ KnotOutcome3 G A B [x, y] [x', y'] F := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK
  have p1 := k1 a b x y ha hb rfl rfl
  have p2 := k2 a b x' y' ha hb rfl rfl
  have aA : a ∈ A := List.mem_of_mem_head? ha
  have bA : b ∈ A := List.mem_of_getLast? hb
  have hab : a ≠ b := ends_ne i1.2.1 l1 ha hb
  have hxy : x ≠ y := ends_ne i3.2.1 l3 rfl rfl
  have hxy' : x' ≠ y' := ends_ne i4.2.1 l4 rfl rfl
  have p₁P : p₁ ∈ P := List.mem_of_mem_head? h₁
  have p₂P : p₂ ∈ P := List.mem_of_getLast? h₂
  have WA : ∀ w, (w ∈ B ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → w ∉ A := by
    intro w hw hA; have := d1 w hA; tauto
  have WAV : ∀ w, (w ∈ B ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → w ∈ AV := fun w hw => (hAV w).mpr (Or.inr hw)
  have AAV : ∀ w ∈ A, w ∈ AV := fun w hw => (hAV w).mpr (Or.inl hw)
  have ax : G.Adj a x := by have := (p1.2 x (by simp)).1; tauto
  have ax' : G.Adj a x' := by have := (p2.2 x' (by simp)).1; tauto
  have nay : ¬ G.Adj a y := (p1.2 y (by simp)).1.mpr rfl
  have nay' : ¬ G.Adj a y' := (p2.2 y' (by simp)).1.mpr rfl
  have by_ : G.Adj b y := by have := (p1.2 y (by simp)).2; tauto
  have by' : G.Adj b y' := by have := (p2.2 y' (by simp)).2; tauto
  have nbx : ¬ G.Adj b x := (p1.2 x (by simp)).2.mpr rfl
  have nbx' : ¬ G.Adj b x' := (p2.2 x' (by simp)).2.mpr rfl
  have aW : ∀ w, (w ∈ B ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → G.Adj a w → w = x ∨ w = x' := by
    intro w hw h
    rcases hw with hw | hw | hw
    · exact absurd h (e1 a aA w hw)
    · simp at hw; rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact absurd h nay
    · simp at hw; rcases hw with rfl | rfl
      · exact Or.inr rfl
      · exact absurd h nay'
  have bW : ∀ w, (w ∈ B ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → G.Adj b w → w = y ∨ w = y' := by
    intro w hw h
    rcases hw with hw | hw | hw
    · exact absurd h (e1 b bA w hw)
    · simp at hw; rcases hw with rfl | rfl
      · exact absurd h nbx
      · exact Or.inl rfl
    · simp at hw; rcases hw with rfl | rfl
      · exact absurd h nbx'
      · exact Or.inr rfl
  have xW : x ∈ [x, y] := by simp
  have x'W : x' ∈ [x', y'] := by simp
  have yW : y ∈ [x, y] := by simp
  have y'W : y' ∈ [x', y'] := by simp
  have N1A : ∀ u ∈ A, u ∈ N1 → u = a := by
    intro u hu h; rcases (hN1 u).mp h with h | h | h
    · exact h
    · exact absurd hu (WA u (Or.inr (Or.inl (h ▸ xW))))
    · exact absurd hu (WA u (Or.inr (Or.inr (h ▸ x'W))))
  have N2A : ∀ u ∈ A, u ∈ N2 → u = b := by
    intro u hu h; rcases (hN2 u).mp h with h | h | h
    · exact h
    · exact absurd hu (WA u (Or.inr (Or.inl (h ▸ yW))))
    · exact absurd hu (WA u (Or.inr (Or.inr (h ▸ y'W))))
  have N1W : ∀ w, (w ∈ B ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → w ∈ N1 → G.Adj a w := by
    intro w hw h; rcases (hN1 w).mp h with h | h | h
    · exact absurd (h ▸ aA) (WA w hw)
    · exact h ▸ ax
    · exact h ▸ ax'
  have N2W : ∀ w, (w ∈ B ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → w ∈ N2 → G.Adj b w := by
    intro w hw h; rcases (hN2 w).mp h with h | h | h
    · exact absurd (h ▸ bA) (WA w hw)
    · exact h ▸ by_
    · exact h ▸ by'
  have aN1W : ∀ w, (w ∈ B ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → G.Adj a w → w ∈ N1 := by
    intro w hw h; rcases aW w hw h with rfl | rfl
    · exact (hN1 _).mpr (Or.inr (Or.inl rfl))
    · exact (hN1 _).mpr (Or.inr (Or.inr rfl))
  have bN2W : ∀ w, (w ∈ B ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → G.Adj b w → w ∈ N2 := by
    intro w hw h; rcases bW w hw h with rfl | rfl
    · exact (hN2 _).mpr (Or.inr (Or.inl rfl))
    · exact (hN2 _).mpr (Or.inr (Or.inr rfl))
  have Wne : ∀ w, (w ∈ B ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → ∀ u ∈ A, w ≠ u :=
    fun w hw u hu e => WA w hw (e ▸ hu)
  rcases hcase with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c0, -, -, c4⟩ | ⟨c0, -⟩
  · left
    refine ⟨P, a, p₁, p₂, ha, hP, hPF, h₁, h₂, ?_, ?_, c2, ?_⟩
    · intro w hw
      constructor
      · intro h
        rcases c3 p₁ p₁P w (WAV w hw) (Wne w hw a aA) h with ⟨-, h'⟩ | ⟨-, h'⟩
        · exact N1W w hw h'
        · exact absurd h' (WA w hw)
      · intro h; exact c1 w (aN1W w hw h) (Wne w hw a aA)
    · intro v hv hv1 w hw h
      rcases c3 v hv w (WAV w hw) (Wne w hw a aA) h with ⟨e, -⟩ | ⟨-, h'⟩
      · exact hv1 e
      · exact WA w hw h'
    · intro v hv hv2 u hu hua h
      rcases c3 v hv u (AAV u hu) hua h with ⟨-, h'⟩ | ⟨e, -⟩
      · exact hua (N1A u hu h')
      · exact hv2 e
  · right
    have hPl : 2 ≤ P.length := by
      have := List.length_pos_iff.mpr hP.1
      rcases hev with ⟨k, hk⟩; omega
    have hp12 : p₁ ≠ p₂ := ends_ne hP.2.1 hPl h₁ h₂
    refine ⟨P, a, b, p₁, p₂, ha, hb, hP, ?_, hPF, h₁, h₂, ?_, ?_, ?_, ?_⟩
    · rcases hev with ⟨k, hk⟩
      refine ⟨P.length / 2 - 1, ?_⟩; omega
    · intro w hw
      constructor
      · intro h
        rcases c3 p₁ p₁P w (WAV w hw) h with ⟨-, h'⟩ | ⟨e, -⟩
        · exact N1W w hw h'
        · exact absurd e hp12
      · intro h; exact c1 w (aN1W w hw h) (Wne w hw a aA)
    · intro w hw
      constructor
      · intro h
        rcases c3 p₂ p₂P w (WAV w hw) h with ⟨e, -⟩ | ⟨-, h'⟩
        · exact absurd e.symm hp12
        · exact N2W w hw h'
      · intro h; exact c2 w (bN2W w hw h) (Wne w hw b bA)
    · intro v hv hv1 hv2 w hw h
      rcases c3 v hv w (WAV w hw) h with ⟨e, -⟩ | ⟨e, -⟩
      · exact hv1 e
      · exact hv2 e
    · intro v hv u hu h
      rcases c3 v hv u (AAV u hu) h with ⟨e, h'⟩ | ⟨e, h'⟩
      · exact Or.inl ⟨e, N1A u hu h'⟩
      · exact Or.inr ⟨e, N2A u hu h'⟩
  · exfalso; rcases hev with ⟨k, hk⟩; rcases c4 with ⟨m, hm⟩; omega
  · exact absurd c0 hab


theorem GS4 {G : SimpleGraph V} {A B : List V} {x y x' y' a a' : V} {F : Set V}
    (hK : IsKnot G A B [x, y] [x', y'])
    (ha : A.head? = some a) (ha' : B.head? = some a')
    (AV M1 M2 : Set V) (hAV : ∀ v, v ∈ AV ↔ (v ∈ A ∨ v ∈ B ∨ v ∈ [x, y] ∨ v ∈ [x', y']))
    (hM : ∀ v, (v ∈ M1 ∨ v ∈ M2) ↔ (v = a ∨ v = x ∨ v = x' ∨ v = y' ∨ v = a'))
    (f : V) (hfF : f ∈ F)
    (hadj : ∀ v, v ∈ M1 ∨ v ∈ M2 → v ≠ x → G.Adj f v)
    (hnb : ∀ v ∈ AV, G.Adj f v → v ∈ M1 ∨ v ∈ M2 ∨ v = x) :
    KnotOutcome4 G A B [x, y] [x', y'] F := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK
  obtain ⟨b, hb⟩ := last_some i1.1
  obtain ⟨b', hb'⟩ := last_some i2.1
  have p1 := k1 a b x y ha hb rfl rfl
  have p3 := k3 a' b' x y ha' hb' rfl rfl
  have aA : a ∈ A := List.mem_of_mem_head? ha
  have a'B : a' ∈ B := List.mem_of_mem_head? ha'
  have hxy : x ≠ y := ends_ne i3.2.1 l3 rfl rfl
  have xC : x ∈ [x, y] := by simp
  have yC : y ∈ [x, y] := by simp
  have x'D : x' ∈ [x', y'] := by simp
  have y'D : y' ∈ [x', y'] := by simp
  have nA : ∀ w, (w ∈ B ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → w ∉ A := by
    intro w hw hA; have := d1 w hA; tauto
  have nB : ∀ w, (w ∈ A ∨ w ∈ [x, y] ∨ w ∈ [x', y']) → w ∉ B := by
    intro w hw hB; have := d2 w hB; have := d1 w; tauto
  have nonx : ∀ v, (v = a ∨ v = x' ∨ v = y' ∨ v = a') → v ≠ x := by
    rintro v (rfl | rfl | rfl | rfl) e
    · exact nA x (Or.inr (Or.inl xC)) (e ▸ aA)
    · exact d3 x xC (e ▸ x'D)
    · exact d3 x xC (e ▸ y'D)
    · exact nB x (Or.inr (Or.inl xC)) (e ▸ a'B)
  have fadj : ∀ v, (v = a ∨ v = x' ∨ v = y' ∨ v = a') → G.Adj f v := by
    intro v hv
    exact hadj v ((hM v).mpr (by tauto)) (nonx v hv)
  have fnb : ∀ v ∈ AV, G.Adj f v → v = a ∨ v = x ∨ v = x' ∨ v = y' ∨ v = a' := by
    intro v hv h
    rcases hnb v hv h with h' | h' | h'
    · exact (hM v).mp (Or.inl h')
    · exact (hM v).mp (Or.inr h')
    · exact Or.inr (Or.inl h')
  refine ⟨x, y, rfl, rfl, f, hfF, ?_, ?_⟩
  · intro w hw
    have wAV : w ∈ AV := (hAV w).mpr (by tauto)
    rcases hw with hw | hw | hw
    · rw [G.adj_comm x w, (p1.1 w hw).1]
      constructor
      · intro h
        rcases fnb w wAV h with h | h | h | h | h
        · exact h
        · exact absurd (h ▸ hw) (nA x (Or.inr (Or.inl xC)))
        · exact absurd (h ▸ hw) (nA x' (Or.inr (Or.inr x'D)))
        · exact absurd (h ▸ hw) (nA y' (Or.inr (Or.inr y'D)))
        · exact absurd (h ▸ hw) (nA a' (Or.inl a'B))
      · intro h; exact fadj w (Or.inl h)
    · rw [G.adj_comm x w, (p3.1 w hw).1]
      constructor
      · intro h
        rcases fnb w wAV h with h | h | h | h | h
        · exact absurd (h ▸ hw) (nB a (Or.inl aA))
        · exact absurd (h ▸ hw) (nB x (Or.inr (Or.inl xC)))
        · exact absurd (h ▸ hw) (nB x' (Or.inr (Or.inr x'D)))
        · exact absurd (h ▸ hw) (nB y' (Or.inr (Or.inr y'D)))
        · exact h
      · intro h; exact fadj w (Or.inr (Or.inr (Or.inr h)))
    · have : G.Adj x w := e2 x xC w hw
      simp only [this, iff_true]
      simp at hw; rcases hw with rfl | rfl
      · exact fadj _ (Or.inr (Or.inl rfl))
      · exact fadj _ (Or.inr (Or.inr (Or.inl rfl)))
  · intro h
    rcases fnb y ((hAV y).mpr (Or.inr (Or.inr (Or.inl yC)))) h with h | h | h | h | h
    · exact nA y (Or.inr (Or.inl yC)) (h ▸ aA)
    · exact hxy h.symm
    · exact d3 y yC (h ▸ x'D)
    · exact d3 y yC (h ▸ y'D)
    · exact nB y (Or.inr (Or.inl yC)) (h ▸ a'B)


theorem ncard_le1 {s : Set V} {p : V} (h : ∀ v ∈ s, v = p) : s.ncard ≤ 1 := by
  have : s ⊆ {p} := fun v hv => h v hv
  calc s.ncard ≤ ({p} : Set V).ncard := Set.ncard_le_ncard this (Set.finite_singleton p)
    _ = 1 := Set.ncard_singleton p

theorem SING {W : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : SPGT.IsThreeConn J)
    (R : W → W → List V) (hR : SPGT.IsAppearance J G R) (F : Set V)
    (P : List V) (hP : IsInducedPath G P) (hPF : ∀ z ∈ P, z ∈ F)
    (hPd : ∀ z ∈ P, z ∉ SPGT.appVerts J R) (p₁ p₂ : V)
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (b₁ b₂ : W) (r₁ r₂ x : V) (hb : J.Adj b₁ b₂) (hx : R b₁ b₂ = [x])
    (hr₁ : (R b₁ b₂).head? = some r₁) (hr₂ : (R b₁ b₂).getLast? = some r₂)
    (hcase : ((∀ x ∈ SPGT.appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
              ∀ z ∈ P, ∀ x ∈ SPGT.appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ SPGT.appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) ∨
           ((∀ x ∈ SPGT.appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ SPGT.appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ SPGT.appVerts J R, G.Adj z x →
                (z = p₁ ∧ x ∈ SPGT.appN J R b₁) ∨ (z = p₂ ∧ x ∈ SPGT.appN J R b₂)) ∧
              P.length % 2 = (R b₁ b₂).length % 2) ∨
           (p₁ = p₂ ∧ (∀ x, x ∈ SPGT.appN J R b₁ ∨ x ∈ SPGT.appN J R b₂ → x ≠ r₁ → x ≠ r₂ → G.Adj p₁ x) ∧
              (∀ x ∈ SPGT.appVerts J R, G.Adj p₁ x →
                x ∈ SPGT.appN J R b₁ ∨ x ∈ SPGT.appN J R b₂ ∨ x ∈ R b₁ b₂) ∧
              Even ((R b₁ b₂).length - 1)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ SPGT.appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ SPGT.appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ SPGT.appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ SPGT.appN J R b₁) ∨ (z = p₂ ∧ x ∈ SPGT.appN J R b₂)) ∧
              Even (P.length - 1)))
    (hnov : ¬ ∃ R', SPGT.IsAppearance J G R' ∧ SPGT.IsOvershadowed J G R') :
    ∃ f ∈ F, (∀ v, v ∈ SPGT.appN J R b₁ ∨ v ∈ SPGT.appN J R b₂ → v ≠ x → G.Adj f v) ∧
      (∀ v ∈ SPGT.appVerts J R, G.Adj f v →
        v ∈ SPGT.appN J R b₁ ∨ v ∈ SPGT.appN J R b₂ ∨ v = x) := by
  have e1 : r₁ = x := by rw [hx] at hr₁; exact (Option.some.inj hr₁).symm
  have e2 : r₂ = x := by rw [hx] at hr₂; exact (Option.some.inj hr₂).symm
  have p₁P : p₁ ∈ P := List.mem_of_mem_head? h₁
  have notA : ¬ ((∀ x ∈ SPGT.appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
              ∀ z ∈ P, ∀ x ∈ SPGT.appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ SPGT.appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) := by
    rintro ⟨-, ⟨v, hv, hvne, -⟩, -⟩
    rw [hx, List.mem_singleton] at hv; exact hvne (hv.trans e1.symm)
  have long : 2 ≤ P.length → Odd P.length → False := by
    intro hl hodd
    obtain ⟨R', hR', hsame, -, -, -, -, -, hRP⟩ :=
      SPGT.S58.rung_replace_crst G hG J hJ R hR P hP hPd p₁ p₂ h₁ h₂ b₁ b₂ r₁ r₂ hb hr₁ hr₂ hcase
    have hRP := hRP notA
    apply hnov
    refine ⟨R', hR', b₁, b₂, hb, by rw [hRP]; exact hodd, by rw [hRP]; rcases hodd with ⟨k, hk⟩; omega,
      x, ncard_le1 (p := p₁) ?_, ncard_le1 (p := p₂) ?_⟩
    · rintro v ⟨⟨u, hu, hv⟩, hnx⟩
      by_cases hub : u = b₂
      · rw [hub, hRP, h₁] at hv; exact (Option.some.inj hv).symm
      · exfalso; apply hnx
        have hs : s(b₁, u) ≠ s(b₁, b₂) := by
          intro e; rw [Sym2.eq_iff] at e; rcases e with ⟨-, e⟩ | ⟨e, -⟩
          · exact hub e
          · exact J.ne_of_adj hb e
        rw [hsame b₁ u hu hs] at hv
        refine (hR.2.2.2.1 b₁ b₂ u hb hu (Ne.symm hub) x (by rw [hx]; simp) v
          (List.mem_of_mem_head? hv)).mpr ⟨by rw [hx]; rfl, hv⟩
    · rintro v ⟨⟨u, hu, hv⟩, hnx⟩
      by_cases hub : u = b₁
      · rw [hub, (hR'.1 b₁ b₂ hb).2, hRP, List.head?_reverse, h₂] at hv
        exact (Option.some.inj hv).symm
      · exfalso; apply hnx
        have hs : s(b₂, u) ≠ s(b₁, b₂) := by
          intro e; rw [Sym2.eq_iff] at e; rcases e with ⟨e, -⟩ | ⟨-, e⟩
          · exact J.ne_of_adj hb e.symm
          · exact hub e
        rw [hsame b₂ u hu hs] at hv
        have hx' : R b₂ b₁ = [x] := by rw [(hR.1 b₁ b₂ hb).2, hx]; rfl
        refine (hR.2.2.2.1 b₂ b₁ u (hb.symm) hu (Ne.symm hub) x (by rw [hx']; simp) v
          (List.mem_of_mem_head? hv)).mpr ⟨by rw [hx']; rfl, hv⟩
  have single : P.length = 1 → p₁ = p₂ := by
    intro hl
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hl
    simp at h₁ h₂; rw [← h₁, ← h₂]
  have hPpos : 1 ≤ P.length := List.length_pos_iff.mpr hP.1
  rcases hcase with hA | ⟨c1, c2, c3, c4⟩ | ⟨e, c1, c2, -⟩ | ⟨-, c1, c2, c3, c4⟩
  · exact absurd hA notA
  · rw [hx] at c4
    by_cases hl : P.length = 1
    · have e12 := single hl
      refine ⟨p₁, hPF p₁ p₁P, ?_, ?_⟩
      · rintro v (hv | hv) hvx
        · exact c1 v hv (e1 ▸ hvx)
        · rw [e12]; exact c2 v hv (e2 ▸ hvx)
      · intro v hv h
        rcases c3 p₁ p₁P v hv h with ⟨-, h'⟩ | ⟨-, h'⟩
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
    · exact (long (by omega) (Nat.odd_iff.mpr (by simpa using c4))).elim
  · refine ⟨p₁, hPF p₁ p₁P, fun v hv hvx => c1 v hv (e1 ▸ hvx) (e2 ▸ hvx), ?_⟩
    intro v hv h
    rcases c2 v hv h with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · rw [hx, List.mem_singleton] at h'; exact Or.inr (Or.inr h')
  · by_cases hl : P.length = 1
    · have e12 := single hl
      refine ⟨p₁, hPF p₁ p₁P, ?_, ?_⟩
      · rintro v (hv | hv) hvx
        · exact c1 v hv (e1 ▸ hvx)
        · rw [e12]; exact c2 v hv (e2 ▸ hvx)
      · intro v hv h
        by_cases hvx : v = x
        · exact Or.inr (Or.inr hvx)
        rcases c3 p₁ p₁P v hv (e1 ▸ hvx) h with ⟨-, h'⟩ | ⟨-, h'⟩
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
    · rcases c4 with ⟨k, hk⟩
      exact (long (by omega) ⟨k, by omega⟩).elim


theorem t3a {A B C : Prop} (h : (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)) (n : ¬ A) : B ∧ C := by tauto
theorem t3b {A B C : Prop} (h : (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)) (n : ¬ B) : A ∧ C := by tauto
theorem t3c {A B C : Prop} (h : (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)) (n : ¬ C) : A ∧ B := by tauto
theorem qsplit {A1 X1 X2 B1 Y1 Y2 A2 B2 : Prop} (D0 : (A1 ∧ X1) ∨ (A1 ∧ X2) ∨ (X1 ∧ X2))
    (D1 : (B1 ∧ Y1) ∨ (B1 ∧ Y2) ∨ (Y1 ∧ Y2)) (D2 : (X1 ∧ Y2) ∨ (X1 ∧ A2) ∨ (Y2 ∧ A2))
    (D3 : (X2 ∧ Y1) ∨ (X2 ∧ B2) ∨ (Y1 ∧ B2)) : (X1 ∧ Y1) ∨ (X2 ∧ Y2) := by tauto

theorem major_case [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    {P₁ P₂ : List V} {x₁ y₁ x₂ y₂ a₁ b₁ a₂ b₂ f : V}
    (hK : IsKnot G P₁ P₂ [x₁, y₁] [x₂, y₂]) (he₁ : Even P₁.length) (he₂ : Even P₂.length)
    (ha₁ : P₁.head? = some a₁) (hb₁ : P₁.getLast? = some b₁)
    (ha₂ : P₂.head? = some a₂) (hb₂ : P₂.getLast? = some b₂)
    (hfK : f ∉ knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂])
    (D0 : (G.Adj f a₁ ∧ G.Adj f x₁) ∨ (G.Adj f a₁ ∧ G.Adj f x₂) ∨ (G.Adj f x₁ ∧ G.Adj f x₂))
    (D1 : (G.Adj f b₁ ∧ G.Adj f y₁) ∨ (G.Adj f b₁ ∧ G.Adj f y₂) ∨ (G.Adj f y₁ ∧ G.Adj f y₂))
    (D2 : (G.Adj f x₁ ∧ G.Adj f y₂) ∨ (G.Adj f x₁ ∧ G.Adj f a₂) ∨ (G.Adj f y₂ ∧ G.Adj f a₂))
    (D3 : (G.Adj f x₂ ∧ G.Adj f y₁) ∨ (G.Adj f x₂ ∧ G.Adj f b₂) ∨ (G.Adj f y₁ ∧ G.Adj f b₂)) :
    ResolvesKnot G P₁ P₂ [x₁, y₁] [x₂, y₂] {v | v ∈ knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂] ∧ G.Adj f v} := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK
  have p11 := (k1 a₁ b₁ x₁ y₁ ha₁ hb₁ rfl rfl).1
  have p12 := (k2 a₁ b₁ x₂ y₂ ha₁ hb₁ rfl rfl).1
  have p21 := (k3 a₂ b₂ x₁ y₁ ha₂ hb₂ rfl rfl).1
  have p22 := (k4 a₂ b₂ y₂ x₂ ha₂ hb₂ rfl rfl).1
  have fP1 : f ∉ P₁ := fun h => hfK (Or.inl h)
  have fP2 : f ∉ P₂ := fun h => hfK (Or.inr (Or.inl h))
  have fx1 : f ≠ x₁ := fun h => hfK (Or.inr (Or.inr (Or.inl (by simp [h]))))
  have fy1 : f ≠ y₁ := fun h => hfK (Or.inr (Or.inr (Or.inl (by simp [h]))))
  have fx2 : f ≠ x₂ := fun h => hfK (Or.inr (Or.inr (Or.inr (by simp [h]))))
  have fy2 : f ≠ y₂ := fun h => hfK (Or.inr (Or.inr (Or.inr (by simp [h]))))
  have a₁P : a₁ ∈ P₁ := List.mem_of_mem_head? ha₁
  have b₁P : b₁ ∈ P₁ := List.mem_of_getLast? hb₁
  have a₂P : a₂ ∈ P₂ := List.mem_of_mem_head? ha₂
  have b₂P : b₂ ∈ P₂ := List.mem_of_getLast? hb₂
  have nxy1 : ¬ G.Adj x₁ y₁ := by
    have := i3.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩
    simp at this; exact fun h => ((SimpleGraph.compl_adj G x₁ y₁).mp this).2 h
  have hxy1 : x₁ ≠ y₁ := ends_ne i3.2.1 l3 rfl rfl
  have hodd : ∀ (P : List V), IsInducedPath G P → Even P.length → ∀ a b, P.head? = some a →
      P.getLast? = some b → (∀ w ∈ P, (G.Adj w x₁ ↔ w = a) ∧ (G.Adj w y₁ ↔ w = b)) →
      f ∉ P → x₁ ∉ P → y₁ ∉ P → (∀ v ∈ P, ¬ G.Adj f v) → G.Adj f x₁ → G.Adj f y₁ → False := by
    intro P hP hev a b ha hb hpat hf hx hy hz hfx hfy
    have := S9C_hole3 (H := G) hG.1 P hP x₁ y₁ f hx hy hf hxy1 (Ne.symm fx1) (Ne.symm fy1)
      (fun v hv => by rw [G.adj_comm, (hpat v hv).1, ha]; exact ⟨fun h => h ▸ rfl, fun h => (Option.some.inj h).symm⟩)
      (fun v hv => by rw [G.adj_comm, (hpat v hv).2, hb]; exact ⟨fun h => h ▸ rfl, fun h => (Option.some.inj h).symm⟩)
      hz hfx hfy nxy1
    rcases hev with ⟨k, hk⟩; rcases this with ⟨m, hm⟩; omega
  have x1P1 : x₁ ∉ P₁ := fun h => (d1 x₁ h).2.1 (by simp)
  have y1P1 : y₁ ∉ P₁ := fun h => (d1 y₁ h).2.1 (by simp)
  have x1P2 : x₁ ∉ P₂ := fun h => (d2 x₁ h).1 (by simp)
  have y1P2 : y₁ ∉ P₂ := fun h => (d2 y₁ h).1 (by simp)
  have nb1 : ∃ u ∈ P₁, G.Adj f u := by
    by_contra hc; push Not at hc
    have h1 := hc a₁ a₁P; have h2 := hc b₁ b₁P
    exact hodd P₁ i1 he₁ a₁ b₁ ha₁ hb₁ (fun w hw => ⟨(p11 w hw).1, (p11 w hw).2⟩) fP1 x1P1 y1P1 hc
      (t3a D0 h1).1 (t3a D1 h2).1
  have nb2 : ∃ u ∈ P₂, G.Adj f u := by
    by_contra hc; push Not at hc
    have h1 := hc a₂ a₂P; have h2 := hc b₂ b₂P
    exact hodd P₂ i2 he₂ a₂ b₂ ha₂ hb₂ (fun w hw => ⟨(p21 w hw).1, (p21 w hw).2⟩) fP2 x1P2 y1P2 hc
      (t3c D2 h1).1 (t3c D3 h2).2
  obtain ⟨u1, u1P, fu1⟩ := nb1
  obtain ⟨u2, u2P, fu2⟩ := nb2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; simp only [knotVerts, Set.mem_sdiff, Set.mem_ofPred_eq] at hv ⊢
    rcases hv.1 with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases qsplit D0 D1 D2 D3 with h1 | h1
    · left; intro v hv hX; simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hX
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl
      · exact hX.2 ⟨hX.1, h1.1⟩
      · exact hX.2 ⟨hX.1, h1.2⟩
    · right; intro v hv hX; simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hX
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl
      · exact hX.2 ⟨hX.1, h1.1⟩
      · exact hX.2 ⟨hX.1, h1.2⟩
  · intro h; have := h u1 u1P; simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at this
    exact this.2 ⟨this.1, fu1⟩
  · intro h; have := h u2 u2P; simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at this
    exact this.2 ⟨this.1, fu2⟩
  · intro u hu w hw huQ hwP
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hu hw
    have hfu : ¬ G.Adj f u := fun h => hu.2 ⟨hu.1, h⟩
    have hfw : ¬ G.Adj f w := fun h => hw.2 ⟨hw.1, h⟩
    rw [SimpleGraph.compl_adj]
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at huQ
    rcases hwP with hwP | hwP
    · have pw1 := p11 w hwP; have pw2 := p12 w hwP
      have hd := d1 w hwP
      refine ⟨?_, ?_⟩
      · rintro rfl; rcases huQ with (rfl | rfl) | (rfl | rfl)
        · exact hd.2.1 (by simp)
        · exact hd.2.1 (by simp)
        · exact hd.2.2 (by simp)
        · exact hd.2.2 (by simp)
      rw [G.adj_comm]
      rcases huQ with (rfl | rfl) | (rfl | rfl)
      · rw [pw1.1]; rintro rfl; exact hfw (t3b D0 hfu).1
      · rw [pw1.2]; rintro rfl; exact hfw (t3b D1 hfu).1
      · rw [pw2.1]; rintro rfl; exact hfw (t3c D0 hfu).1
      · rw [pw2.2]; rintro rfl; exact hfw (t3c D1 hfu).1
    · have pw1 := p21 w hwP; have pw2 := p22 w hwP
      have hd := d2 w hwP
      refine ⟨?_, ?_⟩
      · rintro rfl; rcases huQ with (rfl | rfl) | (rfl | rfl)
        · exact hd.1 (by simp)
        · exact hd.1 (by simp)
        · exact hd.2 (by simp)
        · exact hd.2 (by simp)
      rw [G.adj_comm]
      rcases huQ with (rfl | rfl) | (rfl | rfl)
      · rw [pw1.1]; rintro rfl; exact hfw (t3a D2 hfu).2
      · rw [pw1.2]; rintro rfl; exact hfw (t3b D3 hfu).2
      · rw [pw2.2]; rintro rfl; exact hfw (t3a D3 hfu).2
      · rw [pw2.1]; rintro rfl; exact hfw (t3b D2 hfu).2


theorem triLoc {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (p q q' r r' : V) (T : Set V) (hTK : T ⊆ knotVerts P₁ P₂ Q₁ Q₂)
    (hT : ∀ v ∈ T, v = p ∨ v = q ∨ v = q') (hp : p ∈ P₁ ∨ p ∈ P₂) (hq : q ∈ Q₁) (hq' : q' ∈ Q₂)
    (hr : r ∈ Q₁) (hrq : r ≠ q) (hr' : r' ∈ Q₂) (hr'q' : r' ≠ q')
    (hpq : G.Adj p q) (hpq' : G.Adj p q') : IsLocalForKnot G P₁ P₂ Q₁ Q₂ T := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, -⟩ := hK
  have pQ1 : p ∉ Q₁ := by rcases hp with h | h; exacts [(d1 p h).2.1, (d2 p h).1]
  have pQ2 : p ∉ Q₂ := by rcases hp with h | h; exacts [(d1 p h).2.2, (d2 p h).2]
  have qP1 : q ∉ P₁ := fun h => (d1 q h).2.1 hq
  have qP2 : q ∉ P₂ := fun h => (d2 q h).1 hq
  have q'P1 : q' ∉ P₁ := fun h => (d1 q' h).2.2 hq'
  have q'P2 : q' ∉ P₂ := fun h => (d2 q' h).2 hq'
  refine ⟨hTK, ?_, ?_, ?_, ?_⟩
  · rcases hp with hp | hp
    · right; intro v hv hvT
      rcases hT v hvT with rfl | rfl | rfl
      · exact (d1 v hp).1 hv
      · exact qP2 hv
      · exact q'P2 hv
    · left; intro v hv hvT
      rcases hT v hvT with rfl | rfl | rfl
      · exact (d1 v hv).1 hp
      · exact qP1 hv
      · exact q'P1 hv
  · intro h
    rcases hT r (h r hr) with e | e | e
    · exact pQ1 (e ▸ hr)
    · exact hrq e
    · exact d3 r hr (e ▸ hq')
  · intro h
    rcases hT r' (h r' hr') with e | e | e
    · exact pQ2 (e ▸ hr')
    · exact d3 q hq (e ▸ hr')
    · exact hr'q' e
  · intro u hu w hw huP hwQ
    have hu' : u = p := by
      rcases hT u hu with e | e | e
      · exact e
      · subst e; rcases huP with h | h; exacts [absurd h qP1, absurd h qP2]
      · subst e; rcases huP with h | h; exacts [absurd h q'P1, absurd h q'P2]
    subst hu'
    rcases hT w hw with e | e | e
    · subst e; rcases hwQ with h | h; exacts [absurd h pQ1, absurd h pQ2]
    · exact e ▸ hpq
    · exact e ▸ hpq'

theorem rungLoc {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (L : List V) (T : Set V) (hTK : T ⊆ knotVerts P₁ P₂ Q₁ Q₂) (hT : ∀ v ∈ T, v ∈ L)
    (hL : (∀ z ∈ L, z ∈ P₁) ∨ (∀ z ∈ L, z ∈ P₂) ∨ (∃ q, L = [q] ∧ (q ∈ Q₁ ∨ q ∈ Q₂))) :
    IsLocalForKnot G P₁ P₂ Q₁ Q₂ T := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, -⟩ := hK
  obtain ⟨x, hx⟩ := head_some i3.1
  obtain ⟨y, hy⟩ := last_some i3.1
  obtain ⟨x', hx'⟩ := head_some i4.1
  obtain ⟨y', hy'⟩ := last_some i4.1
  have xQ := List.mem_of_mem_head? hx
  have yQ := List.mem_of_getLast? hy
  have x'Q := List.mem_of_mem_head? hx'
  have y'Q := List.mem_of_getLast? hy'
  have hxy := ends_ne i3.2.1 l3 hx hy
  have hxy' := ends_ne i4.2.1 l4 hx' hy'
  rcases hL with hL | hL | ⟨q, rfl, hq⟩
  · refine ⟨hTK, Or.inr fun v hv hvT => (d1 v (hL v (hT v hvT))).1 hv,
      fun h => (d1 x (hL x (hT x (h x xQ)))).2.1 xQ,
      fun h => (d1 x' (hL x' (hT x' (h x' x'Q)))).2.2 x'Q, ?_⟩
    intro u hu w hw _ hwQ
    rcases hwQ with h | h
    · exact absurd h (d1 w (hL w (hT w hw))).2.1
    · exact absurd h (d1 w (hL w (hT w hw))).2.2
  · refine ⟨hTK, Or.inl fun v hv hvT => (d1 v hv).1 (hL v (hT v hvT)),
      fun h => (d2 x (hL x (hT x (h x xQ)))).1 xQ,
      fun h => (d2 x' (hL x' (hT x' (h x' x'Q)))).2 x'Q, ?_⟩
    intro u hu w hw _ hwQ
    rcases hwQ with h | h
    · exact absurd h (d2 w (hL w (hT w hw))).1
    · exact absurd h (d2 w (hL w (hT w hw))).2
  · have hTq : ∀ v ∈ T, v = q := fun v hv => by simpa using hT v hv
    have qP1 : q ∉ P₁ := fun h => by rcases hq with h' | h'; exacts [(d1 q h).2.1 h', (d1 q h).2.2 h']
    have qP2 : q ∉ P₂ := fun h => by rcases hq with h' | h'; exacts [(d2 q h).1 h', (d2 q h).2 h']
    refine ⟨hTK, Or.inl fun v hv hvT => qP1 (hTq v hvT ▸ hv), fun h => ?_, fun h => ?_, ?_⟩
    · exact hxy ((hTq x (h x xQ)).trans (hTq y (h y yQ)).symm)
    · exact hxy' ((hTq x' (h x' x'Q)).trans (hTq y' (h y' y'Q)).symm)
    · intro u hu w hw huP _
      rw [hTq u hu] at huP
      rcases huP with h | h; exacts [absurd h qP1, absurd h qP2]


theorem rungClass (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ : V) (u w : Fin 4) (h : u ≠ w) :
    (∀ z ∈ knotR P₁ P₂ [x₁, y₁] [x₂, y₂] u w, z ∈ P₁) ∨ (∀ z ∈ knotR P₁ P₂ [x₁, y₁] [x₂, y₂] u w, z ∈ P₂) ∨
    (∃ q, knotR P₁ P₂ [x₁, y₁] [x₂, y₂] u w = [q] ∧ (q ∈ [x₁, y₁] ∨ q ∈ [x₂, y₂])) := by
  rcases fin4 u with rfl | rfl | rfl | rfl <;> rcases fin4 w with rfl | rfl | rfl | rfl <;>
    simp [knotR] at h ⊢


theorem sub3_conv {X : Set V} {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : (({a, b, c} : Set V) \ X).Subsingleton) :
    (a ∈ X ∧ b ∈ X) ∨ (a ∈ X ∧ c ∈ X) ∨ (b ∈ X ∧ c ∈ X) := by
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : c ∈ X
  all_goals first
    | tauto
    | exact absurd (h (Set.mem_sdiff_of_mem (by simp) ha) (Set.mem_sdiff_of_mem (by simp) hb)) hab
    | exact absurd (h (Set.mem_sdiff_of_mem (by simp) ha) (Set.mem_sdiff_of_mem (by simp) hc)) hac
    | exact absurd (h (Set.mem_sdiff_of_mem (by simp) hb) (Set.mem_sdiff_of_mem (by simp) hc)) hbc

theorem adj_of_ne {p : Prop} {a b : V} (h : ¬ p ↔ a = b) (hne : a ≠ b) : p := by
  by_contra hc; exact hne (h.mp hc)

theorem mem3 {z a b c : V} (h : z ∈ ({a, b, c} : Set V)) : z = a ∨ z = b ∨ z = c := by simpa using h
theorem mem3p {z a b c : V} (h : z ∈ ({a, b, c} : Set V)) : z = c ∨ z = a ∨ z = b := by
  simp at h; tauto
theorem mem3r {z a b c : V} (h : z ∈ ({a, b, c} : Set V)) : z = c ∨ z = b ∨ z = a := by
  simp at h; tauto

theorem avr (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ v : V) :
    (v ∈ P₁ ∨ v ∈ P₂ ∨ v ∈ [x₁, y₁] ∨ v ∈ [x₂, y₂]) ↔
      (v ∈ P₁.reverse ∨ v ∈ P₂.reverse ∨ v ∈ [y₁, x₁] ∨ v ∈ [y₂, x₂]) := by
  simp only [List.mem_reverse, List.mem_cons, List.mem_nil_iff, or_false]; tauto
theorem av1 (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ v : V) :
    (v ∈ P₁ ∨ v ∈ P₂ ∨ v ∈ [x₁, y₁] ∨ v ∈ [x₂, y₂]) ↔
      (v ∈ P₂.reverse ∨ v ∈ P₁ ∨ v ∈ [x₂, y₂] ∨ v ∈ [y₁, x₁]) := by
  simp only [List.mem_reverse, List.mem_cons, List.mem_nil_iff, or_false]; tauto
theorem av2 (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ v : V) :
    (v ∈ P₁ ∨ v ∈ P₂ ∨ v ∈ [x₁, y₁] ∨ v ∈ [x₂, y₂]) ↔
      (v ∈ P₂ ∨ v ∈ P₁.reverse ∨ v ∈ [y₂, x₂] ∨ v ∈ [x₁, y₁]) := by
  simp only [List.mem_reverse, List.mem_cons, List.mem_nil_iff, or_false]; tauto

theorem m3 {v a b c : V} : v ∈ ({a, b, c} : Set V) ↔ v = a ∨ v = b ∨ v = c := by simp
theorem m3p {v a b c : V} : v ∈ ({a, b, c} : Set V) ↔ v = c ∨ v = a ∨ v = b := by simp; tauto
theorem m3r {v a b c : V} : v ∈ ({a, b, c} : Set V) ↔ v = c ∨ v = b ∨ v = a := by simp; tauto
theorem mm {v a b c d e g : V} {P : Prop} (h : (v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = g) ↔ P) :
    (v ∈ ({a, b, c} : Set V) ∨ v ∈ ({d, e, g} : Set V)) ↔ P := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [← h]; tauto

theorem K1main [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ : List V) (x₁ y₁ x₂ y₂ : V) (hK : IsKnot G P₁ P₂ [x₁, y₁] [x₂, y₂])
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : IsConnectedSet G F)
    (hFdisj : Disjoint F (knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂]))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ [x₁, y₁] [x₂, y₂]
      (StrongPerfectGraph.DoubleSplit.attachments G (knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂]) F)) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ [x₁, y₁] [x₂, y₂] {v | v ∈ knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂] ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ [x₁, y₁] [x₂, y₂] ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ [x₁, y₁] [x₂, y₂] ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) P₁ P₂ [x₁, y₁] [x₂, y₂] := by
  have h91 := knot_odd_lengths G hG P₁ P₂ [x₁, y₁] [x₂, y₂] hK
  have ksw1 : IsKnot G P₂.reverse P₁ [x₂, y₂] [y₁, x₁] := knot_swap hK
  have krev : IsKnot G P₁.reverse P₂.reverse [y₁, x₁] [y₂, x₂] := knot_swap ksw1
  have ksw2 : IsKnot G P₂ P₁.reverse [y₂, x₂] [x₁, y₁] := by
    have := knot_swap krev; rwa [List.reverse_reverse] at this
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := hK
  have he₁ : Even P₁.length := by
    rcases h91.1.1 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have he₂ : Even P₂.length := by
    rcases h91.1.2.1 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  have hK : IsKnot G P₁ P₂ [x₁, y₁] [x₂, y₂] :=
    ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩
  obtain ⟨a₁, ha₁⟩ := head_some i1.1
  obtain ⟨b₁, hb₁⟩ := last_some i1.1
  obtain ⟨a₂, ha₂⟩ := head_some i2.1
  obtain ⟨b₂, hb₂⟩ := last_some i2.1
  have ra₁ : P₁.reverse.getLast? = some a₁ := by rw [List.getLast?_reverse]; exact ha₁
  have rb₁ : P₁.reverse.head? = some b₁ := by rw [List.head?_reverse]; exact hb₁
  have ra₂ : P₂.reverse.getLast? = some a₂ := by rw [List.getLast?_reverse]; exact ha₂
  have rb₂ : P₂.reverse.head? = some b₂ := by rw [List.head?_reverse]; exact hb₂
  have re₁ : Even P₁.reverse.length := by simpa using he₁
  have re₂ : Even P₂.reverse.length := by simpa using he₂
  obtain ⟨hR, -, hV, hNall⟩ := knot_appearance G P₁ P₂ x₁ y₁ x₂ y₂ hK he₁ he₂
  obtain ⟨hN0, hN1, hN2, hN3⟩ := hNall a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂
  have hJ := SPGT.S58.threeConn_K4_K33.1
  have hnov : ¬ ∃ R', SPGT.IsAppearance (⊤ : SimpleGraph (Fin 4)) G R' ∧
      SPGT.IsOvershadowed (⊤ : SimpleGraph (Fin 4)) G R' :=
    fun ⟨R', h1, h2⟩ => hOv.1 (overshadowed_K4 G R' h1 h2)
  have a₁P : a₁ ∈ P₁ := List.mem_of_mem_head? ha₁
  have b₁P : b₁ ∈ P₁ := List.mem_of_getLast? hb₁
  have a₂P : a₂ ∈ P₂ := List.mem_of_mem_head? ha₂
  have b₂P : b₂ ∈ P₂ := List.mem_of_getLast? hb₂
  have x1Q : x₁ ∈ [x₁, y₁] := by simp
  have y1Q : y₁ ∈ [x₁, y₁] := by simp
  have x2Q : x₂ ∈ [x₂, y₂] := by simp
  have y2Q : y₂ ∈ [x₂, y₂] := by simp
  have hxy1 : x₁ ≠ y₁ := ends_ne i3.2.1 l3 rfl rfl
  have hxy2 : x₂ ≠ y₂ := ends_ne i4.2.1 l4 rfl rfl
  have nPQ : ∀ u ∈ P₁ ++ P₂, ∀ q ∈ [x₁, y₁] ++ [x₂, y₂], u ≠ q := by
    intro u hu q hq e; subst e
    rw [List.mem_append] at hu hq
    rcases hu with hu | hu <;> rcases hq with hq | hq
    exacts [(d1 u hu).2.1 hq, (d1 u hu).2.2 hq, (d2 u hu).1 hq, (d2 u hu).2 hq]
  have nQQ : ∀ q ∈ [x₁, y₁], ∀ q' ∈ [x₂, y₂], q ≠ q' := fun q hq q' hq' e => d3 q hq (e ▸ hq')
  have dist := fun (u : V) (hu : u ∈ P₁ ++ P₂) (q : V) (hq : q ∈ [x₁, y₁] ++ [x₂, y₂]) => nPQ u hu q hq
  have pa₁ : a₁ ∈ P₁ ++ P₂ := List.mem_append_left _ a₁P
  have pb₁ : b₁ ∈ P₁ ++ P₂ := List.mem_append_left _ b₁P
  have pa₂ : a₂ ∈ P₁ ++ P₂ := List.mem_append_right _ a₂P
  have pb₂ : b₂ ∈ P₁ ++ P₂ := List.mem_append_right _ b₂P
  have qx₁ : x₁ ∈ [x₁, y₁] ++ [x₂, y₂] := by simp
  have qy₁ : y₁ ∈ [x₁, y₁] ++ [x₂, y₂] := by simp
  have qx₂ : x₂ ∈ [x₁, y₁] ++ [x₂, y₂] := by simp
  have qy₂ : y₂ ∈ [x₁, y₁] ++ [x₂, y₂] := by simp
  have hAV : ∀ v, v ∈ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) ↔
      (v ∈ P₁ ∨ v ∈ P₂ ∨ v ∈ [x₁, y₁] ∨ v ∈ [x₂, y₂]) := by intro v; rw [hV]; rfl
  have hAVr : ∀ v, v ∈ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) ↔
      (v ∈ P₁.reverse ∨ v ∈ P₂.reverse ∨ v ∈ [y₁, x₁] ∨ v ∈ [y₂, x₂]) := by
    intro v; rw [hAV]; exact avr P₁ P₂ x₁ y₁ x₂ y₂ v
  have hAV1 : ∀ v, v ∈ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) ↔
      (v ∈ P₂.reverse ∨ v ∈ P₁ ∨ v ∈ [x₂, y₂] ∨ v ∈ [y₁, x₁]) := by
    intro v; rw [hAV]; exact av1 P₁ P₂ x₁ y₁ x₂ y₂ v
  have hAV2 : ∀ v, v ∈ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) ↔
      (v ∈ P₂ ∨ v ∈ P₁.reverse ∨ v ∈ [y₂, x₂] ∨ v ∈ [x₁, y₁]) := by
    intro v; rw [hAV]; exact av2 P₁ P₂ x₁ y₁ x₂ y₂ v
  have hFd : ∀ f ∈ F, f ∉ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) := by
    rw [hV]; exact fun f hf hk => Set.disjoint_left.mp hFdisj hf hk
  by_cases hmaj : ∃ f ∈ F, SPGT.IsMajor (⊤ : SimpleGraph (Fin 4)) G
      (SPGT.appS (knotR P₁ P₂ [x₁, y₁] [x₂, y₂])) (SPGT.appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂])) f
  · obtain ⟨f, hf, -, hsat⟩ := hmaj
    rw [sat_iff hR] at hsat
    have s0 := hsat 0; have s1 := hsat 1; have s2 := hsat 2; have s3 := hsat 3
    rw [hN0] at s0; rw [hN1] at s1; rw [hN2] at s2; rw [hN3] at s3
    have D0 := sub3_conv (dist a₁ pa₁ x₁ qx₁) (dist a₁ pa₁ x₂ qx₂) (nQQ x₁ x1Q x₂ x2Q) s0
    have D1 := sub3_conv (dist b₁ pb₁ y₁ qy₁) (dist b₁ pb₁ y₂ qy₂) (nQQ y₁ y1Q y₂ y2Q) s1
    have D2 := sub3_conv (nQQ x₁ x1Q y₂ y2Q) (fun e => dist a₂ pa₂ x₁ qx₁ e.symm)
      (fun e => dist a₂ pa₂ y₂ qy₂ e.symm) s2
    have D3 := sub3_conv (nQQ y₁ y1Q x₂ x2Q).symm (fun e => dist b₂ pb₂ x₂ qx₂ e.symm)
      (fun e => dist b₂ pb₂ y₁ qy₁ e.symm) s3
    exact Or.inl ⟨f, hf, major_case hG hK he₁ he₂ ha₁ hb₁ ha₂ hb₂
      (fun hk => Set.disjoint_left.mp hFdisj hf hk) D0 D1 D2 D3⟩
  push Not at hmaj
  have hnl : ¬ SPGT.IsLocal (⊤ : SimpleGraph (Fin 4)) (SPGT.appS (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]))
      (SPGT.appN (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]))
      (SPGT.attachments G F (SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]))) := by
    intro hloc; apply hFnl
    have hTK : StrongPerfectGraph.DoubleSplit.attachments G (knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂]) F ⊆
        knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂] := fun v hv => hv.1
    have conv : ∀ v ∈ StrongPerfectGraph.DoubleSplit.attachments G (knotVerts P₁ P₂ [x₁, y₁] [x₂, y₂]) F,
        v ∈ SPGT.attachments G F (SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂])) := by
      intro v hv; obtain ⟨hvK, f, hf, h⟩ := hv
      exact ⟨by rw [hV]; exact hvK, f, hf, h.symm⟩
    rcases hloc with ⟨v, hv⟩ | ⟨u, w, huw, hs⟩
    · rcases fin4 v with rfl | rfl | rfl | rfl
      · rw [hN0] at hv
        exact triLoc hK a₁ x₁ x₂ y₁ y₂ _ hTK (fun z hz => mem3 (hv (conv z hz))) (Or.inl a₁P)
          x1Q x2Q y1Q hxy1.symm y2Q hxy2.symm
          (adj_of_ne ((k1 a₁ b₁ x₁ y₁ ha₁ hb₁ rfl rfl).2 x₁ x1Q).1 hxy1)
          (adj_of_ne ((k2 a₁ b₁ x₂ y₂ ha₁ hb₁ rfl rfl).2 x₂ x2Q).1 hxy2)
      · rw [hN1] at hv
        exact triLoc hK b₁ y₁ y₂ x₁ x₂ _ hTK (fun z hz => mem3 (hv (conv z hz))) (Or.inl b₁P)
          y1Q y2Q x1Q hxy1 x2Q hxy2
          (adj_of_ne ((k1 a₁ b₁ x₁ y₁ ha₁ hb₁ rfl rfl).2 y₁ y1Q).2 hxy1.symm)
          (adj_of_ne ((k2 a₁ b₁ x₂ y₂ ha₁ hb₁ rfl rfl).2 y₂ y2Q).2 hxy2.symm)
      · rw [hN2] at hv
        exact triLoc hK a₂ x₁ y₂ y₁ x₂ _ hTK (fun z hz => mem3p (hv (conv z hz)))
          (Or.inr a₂P) x1Q y2Q y1Q hxy1.symm x2Q hxy2
          (adj_of_ne ((k3 a₂ b₂ x₁ y₁ ha₂ hb₂ rfl rfl).2 x₁ x1Q).1 hxy1)
          (adj_of_ne ((k4 a₂ b₂ y₂ x₂ ha₂ hb₂ rfl rfl).2 y₂ (by simp)).1 hxy2.symm)
      · rw [hN3] at hv
        exact triLoc hK b₂ y₁ x₂ x₁ y₂ _ hTK (fun z hz => mem3r (hv (conv z hz)))
          (Or.inr b₂P) y1Q x2Q x1Q hxy1 y2Q hxy2.symm
          (adj_of_ne ((k3 a₂ b₂ x₁ y₁ ha₂ hb₂ rfl rfl).2 y₁ y1Q).2 hxy1.symm)
          (adj_of_ne ((k4 a₂ b₂ y₂ x₂ ha₂ hb₂ rfl rfl).2 x₂ (by simp)).2 hxy2)
    · exact rungLoc hK _ _ hTK (fun z hz => hs (conv z hz))
        (rungClass P₁ P₂ x₁ y₁ x₂ y₂ u w ((SimpleGraph.top_adj u w).mp huw))
  obtain ⟨P, hP, hPF, p₁, p₂, h₁, h₂, h58⟩ :=
    SPGT.S58.crst_5_8 G hG (⊤ : SimpleGraph (Fin 4)) hJ _ hR F hFconn hFd hnl hmaj
  have hPd : ∀ z ∈ P, z ∉ SPGT.appVerts (⊤ : SimpleGraph (Fin 4)) (knotR P₁ P₂ [x₁, y₁] [x₂, y₂]) :=
    fun z hz => hFd z (hPF z hz)
  rcases h58 with ⟨c₁, c₂, hc₁, hc₂, hnb, hd₁, hd₂, hoth⟩ | ⟨b₁', b₂', r₁, r₂, hb, hr₁, hr₂, hcase⟩
  · exact absurd (outcome1_enlargement_K4 G hG _ hR P hP hPd p₁ p₂ h₁ h₂ c₁ c₂ hc₁ hc₂ hnb hd₁ hd₂ hoth)
      hEnl.1
  rcases fin4 b₁' with rfl | rfl | rfl | rfl <;> rcases fin4 b₂' with rfl | rfl | rfl | rfl
  · exact absurd hb (by simp)
  · rw [show knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 0 1 = P₁ by simp [knotR]] at hr₁ hr₂ hcase
    rw [show r₁ = a₁ from Option.some.inj (hr₁.symm.trans ha₁),
      show r₂ = b₁ from Option.some.inj (hr₂.symm.trans hb₁)] at hcase
    rcases GP hK he₁ ha₁ hb₁ _ _ _ hAV (fun v => by rw [hN0]; exact m3)
      (fun v => by rw [hN1]; exact m3) P hP hPF p₁ p₂ h₁ h₂ hcase with h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · obtain ⟨f, hfF, hadj, hnb⟩ := SING G hG _ hJ _ hR F P hP hPF hPd p₁ p₂ h₁ h₂ 0 2 r₁ r₂ x₁ hb
      (by simp [knotR]) hr₁ hr₂ hcase hnov
    have := GS4 hK ha₁ ha₂ _ _ _ hAV (fun v => by rw [hN0, hN2]; exact mm (by clear * -; tauto))
      f hfF hadj hnb
    exact Or.inr (Or.inr (Or.inr (Or.inl this)))
  · obtain ⟨f, hfF, hadj, hnb⟩ := SING G hG _ hJ _ hR F P hP hPF hPd p₁ p₂ h₁ h₂ 0 3 r₁ r₂ x₂ hb
      (by simp [knotR]) hr₁ hr₂ hcase hnov
    have := GS4 ksw1 rb₂ ha₁ _ _ _ hAV1 (fun v => by rw [hN0, hN3]; exact mm (by clear * -; tauto))
      f hfF hadj hnb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this)))))
  · rw [show knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 1 0 = P₁.reverse by simp [knotR]] at hr₁ hr₂ hcase
    rw [show r₁ = b₁ from Option.some.inj (hr₁.symm.trans rb₁),
      show r₂ = a₁ from Option.some.inj (hr₂.symm.trans ra₁)] at hcase
    rcases GP krev re₁ rb₁ ra₁ _ _ _ hAVr (fun v => by rw [hN1]; exact m3)
      (fun v => by rw [hN0]; exact m3) P hP hPF p₁ p₂ h₁ h₂ hcase with h | h
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))
  · exact absurd hb (by simp)
  · obtain ⟨f, hfF, hadj, hnb⟩ := SING G hG _ hJ _ hR F P hP hPF hPd p₁ p₂ h₁ h₂ 1 2 r₁ r₂ y₂ hb
      (by simp [knotR]) hr₁ hr₂ hcase hnov
    have := GS4 ksw2 ha₂ rb₁ _ _ _ hAV2 (fun v => by rw [hN1, hN2]; exact mm (by clear * -; tauto))
      f hfF hadj hnb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr this)))))
  · obtain ⟨f, hfF, hadj, hnb⟩ := SING G hG _ hJ _ hR F P hP hPF hPd p₁ p₂ h₁ h₂ 1 3 r₁ r₂ y₁ hb
      (by simp [knotR]) hr₁ hr₂ hcase hnov
    have := GS4 krev rb₁ rb₂ _ _ _ hAVr (fun v => by rw [hN1, hN3]; exact mm (by clear * -; tauto))
      f hfF hadj hnb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this))))
  · obtain ⟨f, hfF, hadj, hnb⟩ := SING G hG _ hJ _ hR F P hP hPF hPd p₁ p₂ h₁ h₂ 2 0 r₁ r₂ x₁ hb
      (by simp [knotR]) hr₁ hr₂ hcase hnov
    have := GS4 hK ha₁ ha₂ _ _ _ hAV (fun v => by rw [hN2, hN0]; exact mm (by clear * -; tauto))
      f hfF hadj hnb
    exact Or.inr (Or.inr (Or.inr (Or.inl this)))
  · obtain ⟨f, hfF, hadj, hnb⟩ := SING G hG _ hJ _ hR F P hP hPF hPd p₁ p₂ h₁ h₂ 2 1 r₁ r₂ y₂ hb
      (by simp [knotR]) hr₁ hr₂ hcase hnov
    have := GS4 ksw2 ha₂ rb₁ _ _ _ hAV2 (fun v => by rw [hN2, hN1]; exact mm (by clear * -; tauto))
      f hfF hadj hnb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr this)))))
  · exact absurd hb (by simp)
  · rw [show knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 2 3 = P₂ by simp [knotR]] at hr₁ hr₂ hcase
    rw [show r₁ = a₂ from Option.some.inj (hr₁.symm.trans ha₂),
      show r₂ = b₂ from Option.some.inj (hr₂.symm.trans hb₂)] at hcase
    rcases GP ksw2 he₂ ha₂ hb₂ _ _ _ hAV2 (fun v => by rw [hN2]; exact m3r)
      (fun v => by rw [hN3]; exact m3p) P hP hPF p₁ p₂ h₁ h₂ hcase with h | h
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h)))))
  · obtain ⟨f, hfF, hadj, hnb⟩ := SING G hG _ hJ _ hR F P hP hPF hPd p₁ p₂ h₁ h₂ 3 0 r₁ r₂ x₂ hb
      (by simp [knotR]) hr₁ hr₂ hcase hnov
    have := GS4 ksw1 rb₂ ha₁ _ _ _ hAV1 (fun v => by rw [hN3, hN0]; exact mm (by clear * -; tauto))
      f hfF hadj hnb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this)))))
  · obtain ⟨f, hfF, hadj, hnb⟩ := SING G hG _ hJ _ hR F P hP hPF hPd p₁ p₂ h₁ h₂ 3 1 r₁ r₂ y₁ hb
      (by simp [knotR]) hr₁ hr₂ hcase hnov
    have := GS4 krev rb₁ rb₂ _ _ _ hAVr (fun v => by rw [hN3, hN1]; exact mm (by clear * -; tauto))
      f hfF hadj hnb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl this))))
  · rw [show knotR P₁ P₂ [x₁, y₁] [x₂, y₂] 3 2 = P₂.reverse by simp [knotR]] at hr₁ hr₂ hcase
    rw [show r₁ = b₂ from Option.some.inj (hr₁.symm.trans rb₂),
      show r₂ = a₂ from Option.some.inj (hr₂.symm.trans ra₂)] at hcase
    rcases GP ksw1 re₂ rb₂ ra₂ _ _ _ hAV1 (fun v => by rw [hN3]; exact m3p)
      (fun v => by rw [hN2]; exact m3r) P hP hPF p₁ p₂ h₁ h₂ hcase with h | h
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
  · exact absurd hb (by simp)

end SPGT.S9D.K1

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G) (P₁ P₂ Q₁ Q₂ : List V) (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (F : Set V) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFdisj : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hFnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (StrongPerfectGraph.DoubleSplit.attachments G (knotVerts P₁ P₂ Q₁ Q₂) F))
    (hQ : Q₁.length = 2 ∧ Q₂.length = 2) :
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ {v | v ∈ knotVerts P₁ P₂ Q₁ Q₂ ∧ G.Adj f v}) ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome2 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome3 G A B C D F) P₁ P₂ Q₁ Q₂ ∨
    UpToKnotSymmetry (fun A B C D => KnotOutcome4 G A B C D F) P₁ P₂ Q₁ Q₂ := by
  obtain ⟨x₁, y₁, rfl⟩ : ∃ a b, Q₁ = [a, b] := by
    match Q₁, hQ.1 with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨x₂, y₂, rfl⟩ : ∃ a b, Q₂ = [a, b] := by
    match Q₂, hQ.2 with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  exact SPGT.S9D.K1.K1main G hG P₁ P₂ x₁ y₁ x₂ y₂ hK hEnl hOv F hFconn hFdisj hFnl
