-- Prove2me | solution 1 for Prove2MeIndependentGeneralPosition.sum_and_product
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:42:25.790228+00:00
-- url     : https://prove2.me/submissions/9fcd81bf-b798-403f-a553-17d195614150

import Definitions.hex_7c.hex_99.Def_Prove2MeIndependentGeneralPosition

open Prove2MeIndependentGeneralPosition Finset SimpleGraph

-- The mixed inequality and nearest-anchor construction follow the written proof at
-- https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/general-position-nordhaus-gaddum/PROOF.md
-- We prove the critical graph bound by Hall's theorem and use local matching exchanges.
namespace PositionBound
noncomputable section
open scoped Classical
variable {n : ℕ}
local notation "V" => Fin n
local notation "F" => Finset (Fin n)
variable {G : SimpleGraph (Fin n)} {A B S T : Finset (Fin n)} {x y z : Fin n}

def clique (G : SimpleGraph V) (A : F) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y

def gp (G : SimpleGraph V) (A : F) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z →
    G.Reachable x y → G.Reachable y z → G.dist x z ≠ G.dist x y + G.dist y z

def cost (P : F → Prop) (S : F) :=
  sInf {k : ℕ | ∃ C : Finset F, C.card = k ∧ (∀ a ∈ C, P a) ∧ S ⊆ C.biUnion id}

variable {P : Finset (Fin n) → Prop}
class Valid (P : F → Prop) : Prop where
  single : ∀ x, P {x}
  mono : ∀ {A B}, A ⊆ B → P B → P A

instance (G : SimpleGraph V) : Valid (clique G) where
  single := by simp [clique]
  mono h p a ha b hb := p a (h ha) b (h hb)
instance (G : SimpleGraph V) : Valid (gp G) where
  single := by simp [gp]
  mono h p := ⟨fun a ha b hb => p.1 a (h ha) b (h hb),
    fun a ha b hb c hc => p.2 a (h ha) b (h hb) c (h hc)⟩

lemma upper {C : Finset F} (p : ∀ a ∈ C, P a) (h : S ⊆ C.biUnion id) : cost P S ≤ C.card :=
  Nat.sInf_le (s := {k : ℕ | ∃ D : Finset F, D.card = k ∧ (∀ a ∈ D, P a) ∧ S ⊆ D.biUnion id}) ⟨C, rfl, p, h⟩

lemma one (h : P S) : cost P S ≤ 1 := by
  simpa using upper (P := P) (S := S) (C := {S}) (by simpa) (by simp)

variable [Valid P]
lemma cover (P : F → Prop) [Valid P] (S : F) :
    ∃ C : Finset F, C.card = cost P S ∧ (∀ a ∈ C, P a) ∧ S ⊆ C.biUnion id := by
  apply Nat.sInf_mem (s := {k : ℕ | ∃ D : Finset F, D.card = k ∧ (∀ a ∈ D, P a) ∧ S ⊆ D.biUnion id})
  exact ⟨_, S.image fun x => {x}, rfl, by simp [Valid.single], by simp [subset_iff]⟩

lemma mono (P : F → Prop) [Valid P] (h : A ⊆ B) : cost P A ≤ cost P B := by
  obtain ⟨C,e,p,c⟩ := cover P B
  exact e ▸ upper p (h.trans c)

lemma cheap (P : F → Prop) [Valid P] (A : F) : cost P A ≤ A.card := by
  exact (upper (S := A) (P := P) (C := A.image fun x => {x})
    (by simp [Valid.single]) (by simp [subset_iff])).trans card_image_le

lemma sub (P : F → Prop) [Valid P] (h : S ⊆ A ∪ B) : cost P S ≤ cost P A + cost P B := by
  obtain ⟨C,e,p,c⟩ := cover P A
  obtain ⟨D,f,q,d⟩ := cover P B
  rw [← e, ← f]
  apply le_trans _ (card_union_le C D)
  exact upper (by simp only [mem_union]; grind) (by rw [union_biUnion]; exact h.trans (union_subset_union c d))

def apart (G : SimpleGraph V) (A B : F) :=
  ∀ x ∈ A, ∀ y ∈ B, x ≠ y ∧ ¬G.Adj x y
lemma apart.symm (h : apart G A B) : apart G B A := fun y hy x hx =>
  ⟨(h x hx y hy).1.symm, fun e => (h x hx y hy).2 e.symm⟩
lemma apart.disj (h : apart G A B) : Disjoint A B :=
  disjoint_left.mpr fun x hx hy => (h x hx x hy).1 rfl

local notation "K" => cost (clique G)
local notation "L" => cost (gp G)
lemma plus (h : apart G A B) : K (A ∪ B) = K A + K B := by
  refine le_antisymm (sub _ Subset.rfl) ?_
  obtain ⟨C,e,p,c⟩ := cover (clique G) (A ∪ B)
  let Q := fun t : F => ∃ x ∈ A, x ∈ t
  have u : K A ≤ (C.filter Q).card := by
    apply upper (fun t ht => p t (mem_filter.mp ht).1)
    intro x hx
    obtain ⟨t,ht,hx'⟩ := mem_biUnion.mp (c (mem_union_left B hx))
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,x,hx,hx'⟩,hx'⟩
  have v : K B ≤ (C.filter (fun t => ¬ Q t)).card := by
    apply upper (fun t ht => p t (mem_filter.mp ht).1)
    intro y hy
    obtain ⟨t,ht,hy'⟩ := mem_biUnion.mp (c (mem_union_right A hy))
    refine mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,?_⟩,hy'⟩
    rintro ⟨x,hx,hx'⟩
    exact (h x hx y hy).2 (p t ht x hx' y hy' (h x hx y hy).1)
  exact (Nat.add_le_add u v).trans_eq ((card_filter_add_card_filter_not Q).trans e)

def critical (G : SimpleGraph V) (S : F) := ∀ x ∈ S, cost (clique G) (S.erase x) < cost (clique G) S
lemma core (G : SimpleGraph V) (S : F) : ∃ W ⊆ S, cost (clique G) W = cost (clique G) S ∧ critical G W := by
  let D := S.powerset.filter (fun W => cost (clique G) W = cost (clique G) S)
  obtain ⟨W,hW,m⟩ := exists_min_image D card ⟨S,by simp [D]⟩
  obtain ⟨a,b⟩ := mem_filter.mp hW
  refine ⟨W,mem_powerset.mp a,b,fun x hx => ?_⟩
  apply lt_of_le_of_ne (mono _ (erase_subset _ _))
  intro e
  exact (card_erase_lt_of_mem hx).not_ge (m _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp a)),e.trans b⟩))

lemma critical.left (c : critical G (A ∪ B)) (h : apart G A B) : critical G A := by
  intro x hx
  have t := c x (mem_union_left B hx)
  rw [plus h] at t
  have e : (A ∪ B).erase x = A.erase x ∪ B := by
    have : x ∉ B := disjoint_left.mp h.disj hx
    ext; simp; grind
  rw [e,plus (show apart G (A.erase x) B from fun y hy => h y (mem_erase.mp hy).2)] at t
  omega

lemma absorb (c : critical G S) (hx : x ∈ S) (e : G.Adj x y) : K (insert y S) ≤ K S := by
  have p : clique G {x,y} := by
    intro a ha b hb ne
    simp at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact e | exact e.symm
  have := sub (clique G) (show insert y S ⊆ S.erase x ∪ {x,y} by grind)
  have := one p
  have := c x hx
  omega

def linked (G : SimpleGraph V) (S : F) :=
  ∀ A : F, A.Nonempty → A ⊂ S → ∃ a ∈ A, ∃ b ∈ S \ A, G.Adj a b

def blocks (G : SimpleGraph V) (D : Finset F) :=
  (∀ A ∈ D, A.Nonempty ∧ critical G A ∧ linked G A) ∧
  ∀ A ∈ D, ∀ B ∈ D, A ≠ B → apart G A B

local notation "U" => (fun D : Finset (Finset (Fin n)) => Finset.biUnion D id)
lemma blocks.mono {D E : Finset F} (b : blocks G D) (h : E ⊆ D) : blocks G E :=
  ⟨fun A a => b.1 A (h a),fun A a B d => b.2 A (h a) B (h d)⟩
lemma blocks.sep {D : Finset F} (b : blocks G (insert A D)) (h : A ∉ D) : apart G A (U D) := by
  intro x hx y hy
  obtain ⟨B,hB,hy⟩ := mem_biUnion.mp hy
  exact b.2 A (mem_insert_self ..) B (mem_insert_of_mem hB) (by grind) x hx y hy

lemma splitCore (c : critical G S) : ∃ D, blocks G D ∧ U D = S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · by_cases l : linked G S
      · exact ⟨{S},⟨by simp [ne,c,l],by simp⟩,by simp⟩
      unfold linked at l
      push Not at l
      obtain ⟨A,na,lt,h⟩ := l
      have sep : apart G A (S \ A) := fun x hx y hy => ⟨by grind,h x hx y hy⟩
      have eq := union_sdiff_of_subset lt.1
      have c' : critical G (A ∪ (S \ A)) := eq.symm ▸ c
      obtain ⟨D,d,ed⟩ := ih A lt (c'.left sep)
      obtain ⟨E,e,ee⟩ := ih (S \ A) (by obtain ⟨x,hx⟩ := na; constructor <;> grind)
        ((show critical G ((S \ A) ∪ A) by rwa [union_comm]).left sep.symm)
      refine ⟨D ∪ E,⟨?_,?_⟩,?_⟩
      · intro T ht
        exact (mem_union.mp ht).elim (d.1 T) (e.1 T)
      · have cross : ∀ B ∈ D, ∀ C ∈ E, apart G B C := by
          intro B hb C hc x hx y hy
          exact sep x (ed ▸ mem_biUnion.mpr ⟨B,hb,hx⟩) y (ee ▸ mem_biUnion.mpr ⟨C,hc,hy⟩)
        intro B hb C hc hn
        rcases mem_union.mp hb with hb|hb <;> rcases mem_union.mp hc with hc|hc
        · exact d.2 B hb C hc hn
        · exact cross B hb C hc
        · exact (cross C hc B hb).symm
        · exact e.2 B hb C hc hn
      · exact (show U (D ∪ E) = U D ∪ U E from union_biUnion).trans
          ((congrArg₂ (· ∪ ·) ed ee).trans eq)
    · exact ⟨∅,by simp [blocks],by simp [not_nonempty_iff_eq_empty.mp ne]⟩

def boundary (G : SimpleGraph V) (S W : F) :=
  (S \ W).filter (fun x => ∃ y ∈ W, G.Adj y x)

lemma enlarge {D : Finset F} (b : blocks G D) (N : F) (f : V → F)
    (m : ∀ x ∈ N, f x ∈ D ∧ ∃ y ∈ f x, G.Adj y x)
    (i : Set.InjOn f N) : K (U D ∪ N) ≤ K (U D) := by
  induction N using Finset.induction_on generalizing D with
  | empty => simp
  | @insert x N hx ih =>
    obtain ⟨a,y,hy,e⟩ := m x (mem_insert_self ..)
    have r := ih (b.mono (erase_subset (f x) D)) (fun z hz => by
      obtain ⟨d,g⟩ := m z (mem_insert_of_mem hz)
      exact ⟨mem_erase.mpr ⟨fun t => hx ((i (mem_insert_of_mem hz) (mem_insert_self ..) t) ▸ hz),d⟩,g⟩)
      (i.mono (by simp))
    have q := absorb (b.1 _ a).2.1 hy e
    have h : apart G (f x) (U (D.erase (f x))) :=
      blocks.sep (by rwa [insert_erase a]) (notMem_erase _ _)
    have eq : U D = f x ∪ U (D.erase (f x)) := by
      conv => lhs; rw [← insert_erase a]
      simp
    rw [eq, plus h]
    exact (sub _ (show f x ∪ U (D.erase (f x)) ∪ insert x N ⊆
      insert x (f x) ∪ (U (D.erase (f x)) ∪ N) by grind)).trans (Nat.add_le_add q r)

lemma expansion {D : Finset F} (c : critical G S) (l : linked G S)
    (b : blocks G D) (ne : D.Nonempty) (lt : U D ⊂ S) :
    D.card < (boundary G S (U D)).card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    let N := boundary G S (U D)
    have nw : (U D).Nonempty := by
      obtain ⟨A,a⟩ := ne
      obtain ⟨x,h⟩ := (b.1 A a).1
      exact ⟨x,mem_biUnion.mpr ⟨A,a,h⟩⟩
    obtain ⟨v,hv,w,hw,adj⟩ := l _ nw lt
    have wn : w ∈ N := mem_filter.mpr ⟨hw,v,hv,adj⟩
    by_contra! bad
    change N.card ≤ D.card at bad
    let t := fun x : N => D.filter (fun A => ∃ y ∈ A, G.Adj y x.val)
    have hall : ∀ q : Finset N, q.card ≤ (q.biUnion t).card := by
      intro q
      by_cases hq : q.Nonempty
      · let E := D \ q.biUnion t
        have sb : q.biUnion t ⊆ D := by simp [t,subset_iff]; grind
        have card := card_sdiff_add_card_eq_card sb
        change E.card + _ = _ at card
        have im : q.image Subtype.val ⊆ N := by simp [subset_iff]; grind
        have eq := card_image_of_injective q (Subtype.val_injective (p := fun x => x ∈ N))
        have nq := card_le_card im
        by_cases ee : E.Nonempty
        · obtain ⟨a,ha⟩ := hq
          obtain ⟨_,u,hu,eu⟩ := mem_filter.mp a.property
          obtain ⟨A,hA,ua⟩ := mem_biUnion.mp hu
          have hit : A ∈ q.biUnion t := mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hA,u,ua,eu⟩⟩
          have es : E ⊂ D := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hA)).2 hit⟩
          have us : U E ⊆ U D := biUnion_subset_biUnion_of_subset_left id es.1
          have r := ih E es (b.mono es.1) ee (lt_of_le_of_lt us lt)
          have bn : boundary G S (U E) ⊆ N \ q.image Subtype.val := by
            intro x hx
            obtain ⟨hx,y,hy,e⟩ := mem_filter.mp hx
            obtain ⟨B,hB,yb⟩ := mem_biUnion.mp hy
            obtain ⟨db,nb⟩ := mem_sdiff.mp hB
            refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,?_⟩,
              y,us hy,e⟩,?_⟩
            · intro xd
              obtain ⟨C,hC,xc⟩ := mem_biUnion.mp xd
              by_cases bc : B = C
              · subst C; exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨B,hB,xc⟩)
              exact (b.2 B db C hC bc y yb x xc).2 e
            · intro xi
              obtain ⟨j,hj,rfl⟩ := mem_image.mp xi
              exact nb (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨db,y,yb,e⟩⟩)
          have := card_le_card bn
          have := card_sdiff_add_card_eq_card im
          omega
        · have := not_nonempty_iff_eq_empty.mp ee
          rw [this,card_empty] at card
          omega
      · simp [not_nonempty_iff_eq_empty.mp hq]
    obtain ⟨g,i,m⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
    let f := fun x => if h : x ∈ N then g ⟨x,h⟩ else ∅
    have en := enlarge b N f (fun x hx => by
      simpa [f,hx,t] using m ⟨x,hx⟩) (by
        intro x hx y hy e
        simp only [mem_coe] at hx hy
        simp only [f,dif_pos hx,dif_pos hy] at e
        exact congrArg Subtype.val (i e))
    let R := (S \ U D) \ N
    have sep : apart G (U D) R := by
      intro x hx y hy
      obtain ⟨d,g⟩ := mem_sdiff.mp hy
      exact ⟨by grind,fun e => g (mem_filter.mpr ⟨d,x,hx,e⟩)⟩
    have s := sub (clique G) (show S ⊆ (U D ∪ N) ∪ R by unfold R; grind)
    have h := mono (clique G) (show U D ∪ R ⊆ S.erase w by
      have := lt.1; unfold R; grind)
    rw [plus sep] at h
    have := c w (mem_sdiff.mp hw).1
    omega

lemma gallai (c : critical G S) (l : linked G S) : 2 * K S ≤ S.card + 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨W,ws,e,cr⟩ := core G (S.erase x)
      obtain ⟨D,b,rfl⟩ := splitCore cr
      have lt : U D ⊂ S := lt_of_le_of_lt ws (erase_ssubset hx)
      have bound : ∀ E ⊆ D, 2 * K (U E) ≤ (U E).card + E.card := by
        intro E
        induction E using Finset.induction_on with
        | empty => intro; simpa using cheap (clique G) ∅
        | @insert A E ha ind =>
          intro h
          have a := h (mem_insert_self A E)
          have t := b.1 A a
          have u := ih A (lt_of_le_of_lt (show A ⊆ U D from
            fun y hy => mem_biUnion.mpr ⟨A,a,hy⟩) lt) t.2.1 t.2.2
          have v := ind (fun y hy => h (mem_insert_of_mem hy))
          have sep := (b.mono h).sep ha
          have eq : U (insert A E) = A ∪ U E := by simp
          rw [eq, plus sep, card_union_of_disjoint sep.disj, card_insert_of_notMem ha]
          omega
      have u := bound D Subset.rfl
      have v := sub (clique G) (show S ⊆ S.erase x ∪ {x} by grind)
      have j : K {x} ≤ 1 := one (Valid.single x)
      by_cases nd : D.Nonempty
      · have w := expansion c l b nd lt
        have p := card_le_card (show boundary G S (U D) ⊆ S \ U D from filter_subset ..)
        have := card_sdiff_add_card_eq_card lt.1
        omega
      · have t := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
        simp [not_nonempty_iff_eq_empty.mp nd] at u e
        omega
    · have := cheap (clique G) S
      rw [not_nonempty_iff_eq_empty.mp ne,card_empty] at this ⊢
      omega

-- Every class in a minimum cover after deleting y must obstruct adding y back.
lemma obstruction (c : critical G S) (hy : y ∈ S) :
    ∃ C : Finset F, C.card + 1 = K S ∧ (∀ a ∈ C, clique G a) ∧ S.erase y ⊆ U C ∧
      ∀ a ∈ C, ∃ v ∈ a, v ∈ S ∧ Gᶜ.Adj y v ∧ ∀ b ∈ C, v ∈ b → b = a := by
  obtain ⟨C,e,p,h⟩ := cover (clique G) (S.erase y)
  have j : K {y} ≤ 1 := one (Valid.single y)
  have := sub (clique G) (show S ⊆ S.erase y ∪ {y} by grind)
  have t := c y hy
  refine ⟨C,by omega,p,h,?_⟩
  intro a ha
  let D := C.erase a
  let R := S \ U D
  by_contra! bad
  have eq : ∀ v ∈ R, v ≠ y → v ∈ a ∧ G.Adj y v := by
    intro v hv ne
    obtain ⟨vs,vd⟩ := mem_sdiff.mp hv
    have uniq : ∀ b ∈ C, v ∈ b → b = a := fun b hb vb => by
      by_contra t
      exact vd (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨t,hb⟩,vb⟩)
    obtain ⟨b,hb,vb⟩ := mem_biUnion.mp (h (mem_erase.mpr ⟨ne,vs⟩))
    have va : v ∈ a := (uniq b hb vb) ▸ vb
    refine ⟨va,by_contra fun g => ?_⟩
    obtain ⟨d,hd,vd',na⟩ := bad v va vs (show Gᶜ.Adj y v from ⟨ne.symm,g⟩)
    exact na (uniq d hd vd')
  have r : clique G R := by
    intro a' ha' b hb ne
    by_cases f : a' = y
    · subst a'; exact (eq b hb ne.symm).2
    by_cases g : b = y
    · subst b; exact (eq a' ha' ne).2.symm
    exact p a ha _ (eq a' ha' f).1 _ (eq b hb g).1 ne
  have d := upper (S := U D) (C := D) (P := clique G)
    (fun b hb => p b (mem_erase.mp hb).2) Subset.rfl
  have := sub (clique G) (show S ⊆ U D ∪ R by unfold R; grind)
  have := one r
  have : D.card < C.card := card_erase_lt_of_mem ha
  omega

def nbr (G : SimpleGraph V) (S : F) (y : V) := S.filter (Gᶜ.Adj y)
lemma degree (c : critical G S) (hy : y ∈ S) : K S ≤ (nbr G S y).card + 1 := by
  obtain ⟨C,e,_,_,p⟩ := obstruction c hy
  have nz : Nonempty V := ⟨y⟩
  choose! f m s d u using p
  have h := card_le_card_of_injOn (s := C) (t := nbr G S y) f
    (fun a ha => mem_filter.mpr ⟨s a ha,d a ha⟩) (by
      intro a ha b hb ab
      exact (u a ha b hb (ab.symm ▸ m b hb)).symm)
  omega

lemma distinguish (c : critical G S) (hy : y ∈ S) (hz : z ∈ S) (ne : z ≠ y) :
    ∃ v ∈ S, Gᶜ.Adj y v ∧ ¬Gᶜ.Adj z v := by
  obtain ⟨C,_,p,h,o⟩ := obstruction c hy
  obtain ⟨a,ha,za⟩ := mem_biUnion.mp (h (mem_erase.mpr ⟨ne,hz⟩))
  obtain ⟨v,va,vs,d,_⟩ := o a ha
  exact ⟨v,vs,d,fun g => g.2 (p a ha z za v va g.ne)⟩

def paired (G : SimpleGraph V) (T : F) (f : V → V) :=
  ∀ a ∈ T, f a ∈ T ∧ f (f a) = a ∧ Gᶜ.Adj a (f a)
variable {f : Fin n → Fin n}

lemma paired.cut (p : paired G T f) (ha : y ∈ T) : paired G ((T.erase y).erase (f y)) f := by
  intro a h
  obtain ⟨d,e,g⟩ := p a (by grind)
  have := (p y ha).2.1
  exact ⟨by grind,e,g⟩

lemma paired.add (p : paired G T f) (hy : y ∉ T) (hz : z ∉ T) (e : Gᶜ.Adj y z) :
    paired G (insert y (insert z T)) (fun a => if a = y then z else if a = z then y else f a) := by
  intro a ha
  have ne := e.ne
  rcases mem_insert.mp ha with rfl|ha
  · simp [ne.symm,e]
  rcases mem_insert.mp ha with rfl|ha
  · simp [ne,ne.symm,e.symm]
  obtain ⟨m,h,g⟩ := p a ha
  simp [show a ≠ y by grind,show a ≠ z by grind,show f a ≠ y by grind,
    show f a ≠ z by grind,m,h,g]

lemma pair_gp (e : Gᶜ.Adj y z) : gp G {y,z} := by
  constructor
  · intro a ha b hb g
    have := e.2
    have := e.symm.2
    have := g.ne
    grind
  · intro a ha b hb c hc
    grind

lemma paired.bound (p : paired G T f) : 2 * L T ≤ T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T.Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨m,_,e⟩ := p a ha
      have u := ih _ (lt_of_le_of_lt (erase_subset _ _) (erase_ssubset ha)) (p.cut ha)
      have v := sub (gp G) (show T ⊆ (T.erase a).erase (f a) ∪ {a,f a} by grind)
      have := one (pair_gp e)
      have := card_erase_lt_of_mem ha
      have := card_erase_lt_of_mem (mem_erase.mpr ⟨e.ne.symm,m⟩)
      omega
    · have := cheap (gp G) T
      rw [not_nonempty_iff_eq_empty.mp h,card_empty] at this ⊢
      omega

structure Best (G : SimpleGraph V) (S : F) (x : V) (T : F) (f : V → V) : Prop where
  sub : T ⊆ S.erase x
  matchOn : paired G T f
  max : ∀ A ⊆ S.erase x, ∀ g, paired G A g → A.card ≤ T.card
  small : T.card + 3 < 2 * cost (clique G) S

lemma Best.free (b : Best G S x T f) (hy : y ∈ S.erase x \ T) (hz : z ∈ S.erase x \ T) :
    ¬Gᶜ.Adj y z := by
  intro e
  have := b.max _ (by have := b.sub; grind) _ (b.matchOn.add
    (mem_sdiff.mp hy).2 (mem_sdiff.mp hz).2 e)
  rw [card_insert_of_notMem (by have := e.ne; grind),card_insert_of_notMem (mem_sdiff.mp hz).2] at this
  omega

lemma Best.swap (b : Best G S x T f) (hy : y ∈ S.erase x \ T)
    (ha : z ∈ T) (e : Gᶜ.Adj y z) :
    ∃ T' f', Best G S x T' f' ∧ f z ∈ S.erase x \ T' ∧
      (∀ u ∈ S.erase x \ T, u ≠ y → u ∈ S.erase x \ T') ∧
      ∀ a ∈ T, a ≠ z → a ≠ f z → a ∈ T' ∧ f' a = f a := by
  let R := (T.erase z).erase (f z)
  have h := b.sub
  obtain ⟨m,_,d⟩ := b.matchOn z ha
  have ne := d.ne
  have j : f z ∈ T.erase z := mem_erase.mpr ⟨ne.symm,m⟩
  have k := card_erase_add_one j
  have u := card_erase_add_one ha
  have q := (b.matchOn.cut ha).add (y := y) (z := z) (by grind) (by simp) e
  have eq : (insert y (insert z R)).card = T.card := by
    unfold R
    rw [card_insert_of_notMem (by grind),card_insert_of_notMem (by simp)]
    omega
  refine ⟨_,_,⟨?_,q,?_,?_⟩,?_,?_,?_⟩
  · grind
  · rw [eq]; exact b.max
  · rw [eq]; exact b.small
  · grind
  · grind
  · intro a t n1 n2
    simp [show a ≠ y by grind,n1,n2,t]

lemma Best.balance (b : Best G S x T f) (c : critical G S)
    (hy : y ∈ S.erase x \ T) (hz : z ∈ S.erase x \ T) (ne : y ≠ z) :
    Gᶜ.Adj y x ∧ ∀ a ∈ T, Gᶜ.Adj y a ↔ ¬Gᶜ.Adj z (f a) := by
  have bd : ∀ v ∈ S.erase x \ T, nbr G S v ⊆ insert x (nbr G T v) := by
    intro v hv a ha
    obtain ⟨sa,e⟩ := mem_filter.mp ha
    by_cases ax : a = x
    · simp [ax]
    exact mem_insert_of_mem (mem_filter.mpr ⟨by
      by_contra nt
      exact b.free hv (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ax,sa⟩,nt⟩) e,e⟩)
  have low : ∀ v ∈ S.erase x \ T, K S ≤ (nbr G T v).card + 2 := by
    intro v hv
    have := degree c (show v ∈ S by grind)
    have := (card_le_card (bd v hv)).trans (card_insert_le ..)
    omega
  have maps : (nbr G T y).image f ⊆ T \ nbr G T z := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨at',e⟩ := mem_filter.mp ha
    obtain ⟨T',g,b',m,r,_⟩ := b.swap hy at' e
    exact mem_sdiff.mpr ⟨(b.matchOn _ at').1,fun h => b'.free (r z hz ne.symm) m (mem_filter.mp h).2⟩
  have inj : Set.InjOn f (T : Set V) := by
    intro a ha d hd e
    exact (b.matchOn a ha).2.1.symm.trans ((congrArg f e).trans (b.matchOn d hd).2.1)
  have ns : ∀ v, nbr G T v ⊆ T := fun _ => filter_subset .. 
  have eq := card_image_of_injOn (inj.mono (show (nbr G T y : Set V) ⊆ T from ns y))
  have := card_le_card maps
  have := card_sdiff_add_card_eq_card (ns z)
  have := low y hy
  have := low z hz
  have := b.small
  have onto := eq_of_subset_of_card_le maps (by omega)
  constructor
  · by_contra nx
    have r : nbr G S y ⊆ nbr G T y := by
      intro a ha
      rcases mem_insert.mp (bd y hy ha) with rfl|h
      · exact False.elim (nx (mem_filter.mp ha).2)
      · exact h
    have := card_le_card r
    have := degree c (show y ∈ S by grind)
    omega
  · intro a ha
    have fa := (b.matchOn a ha).1
    constructor
    · intro e g
      exact (mem_sdiff.mp (maps (mem_image_of_mem f (mem_filter.mpr ⟨ha,e⟩)))).2 (mem_filter.mpr ⟨fa,g⟩)
    · intro h
      have m : f a ∈ T \ nbr G T z := mem_sdiff.mpr ⟨fa,fun t => h (mem_filter.mp t).2⟩
      rw [← onto] at m
      obtain ⟨d,hd,e⟩ := mem_image.mp m
      exact inj (ns y hd) ha e ▸ (mem_filter.mp hd).2

lemma matching (c : critical G S) (l : linked G S) (hx : x ∈ S) :
    L (S.erase x) + K S ≤ S.card := by
  let D := (S.erase x).powerset.filter (fun T => ∃ f, paired G T f)
  obtain ⟨T,ht,m⟩ := exists_max_image D card ⟨∅,mem_filter.mpr ⟨by simp,id,by simp [paired]⟩⟩
  obtain ⟨st,f,p⟩ := mem_filter.mp ht
  have s := mem_powerset.mp st
  have k := card_sdiff_add_card_eq_card s
  have u := card_erase_add_one hx
  by_cases big : 2 * K S ≤ T.card + 3
  · have := p.bound
    have := cheap (gp G) (S.erase x \ T)
    have := sub (gp G) (show S.erase x ⊆ T ∪ (S.erase x \ T) by grind)
    omega
  exfalso
  have b : Best G S x T f := ⟨s,p,fun A h g q => m _ (mem_filter.mpr ⟨mem_powerset.mpr h,g,q⟩),by omega⟩
  have := gallai c l
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < (S.erase x \ T).card by omega)
  have d := b.balance c hy hz ne
  have r := b.balance c hz hy ne.symm
  have sy : y ∈ S := by grind
  have sz : z ∈ S := by grind
  obtain ⟨a,sa,ya,za⟩ := distinguish c sy sz ne.symm
  have at' : a ∈ T := by
    by_contra h
    have ax : a ≠ x := fun e => za (e.symm ▸ r.1)
    exact b.free hy (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ax,sa⟩,h⟩) ya
  have noBoth : ∀ v ∈ T, Gᶜ.Adj y v → Gᶜ.Adj z v → False := by
    intro v hv yv zv
    have av : a ≠ v := by grind
    have af : a ≠ f v := fun e => (r.2 v hv).mp zv (e ▸ ya)
    obtain ⟨_,_,b₁,h₁,t₁,u₁⟩ := b.swap hy hv yv
    obtain ⟨_,_,b₂,h₂,t₂,u₂⟩ := b.swap hz hv zv
    obtain ⟨m₁,e₁⟩ := u₁ a at' av af
    obtain ⟨m₂,e₂⟩ := u₂ a at' av af
    have i := (b₁.balance c (t₁ z hz ne.symm) h₁ (by have := (p v hv).1; grind)).2 a m₁
    have j := (b₂.balance c (t₂ y hy ne) h₂ (by have := (p v hv).1; grind)).2 a m₂
    rw [e₁] at i
    rw [e₂] at j
    exact za (i.mpr (j.mp ya))
  obtain ⟨w,hw,v,hv,e⟩ := l {x} (by simp) (by constructor <;> grind)
  obtain rfl := mem_singleton.mp hw
  have tv : v ∈ T := by
    by_contra nt
    have vf : v ∈ S.erase w \ T := by grind
    by_cases h : v = y
    · subst v; exact d.1.2 e.symm
    exact (b.balance c vf hy h).1.2 e.symm
  obtain ⟨m',eq,_⟩ := p v tv
  by_cases t : Gᶜ.Adj y (f v)
  · obtain ⟨_,_,b',h',j,_⟩ := b.swap hy m' t
    rw [eq] at h'
    exact (b'.balance c h' (j z hz ne.symm) (by grind)).1.2 e.symm
  · have g : Gᶜ.Adj z (f v) := by
      by_contra q
      exact noBoth v tv ((d.2 v tv).mpr q) ((r.2 v tv).mpr t)
    obtain ⟨_,_,b',h',j,_⟩ := b.swap hz m' g
    rw [eq] at h'
    exact (b'.balance c h' (j y hy ne) (by grind)).1.2 e.symm

def shield (G : SimpleGraph V) (W B : F) :=
  ∀ x ∈ W, ∀ y, G.Adj x y → y ∈ W ∨ y ∈ B

lemma crossWalk (h : shield G S B) (hy : y ∉ S) (w : G.Walk x y) (hx : x ∈ S) :
    ∃ z ∈ B, G.dist z y ≤ w.length := by
  induction w with
  | nil => contradiction
  | @cons x z y e w ih =>
    rcases h x hx z e with hz|hz
    · obtain ⟨a,ha,k⟩ := ih (by assumption) hz
      exact ⟨a,ha,by simp; omega⟩
    · exact ⟨z,hz,by simp; exact (G.dist_le w).trans (Nat.le_succ _)⟩

lemma isolated (h : shield G S ∅) (hx : x ∈ S) (hy : y ∉ S) : ¬G.Reachable x y := by
  rintro ⟨w⟩
  obtain ⟨z,hz,_⟩ := crossWalk h hy w hx
  exact notMem_empty _ hz

lemma two (hx : G.Adj x z) (hy : G.Adj y z) (ne : x ≠ y) (g : ¬G.Adj x y) :
    G.dist x y = 2 := by
  have t := hx.reachable.dist_triangle_left y
  rw [dist_eq_one_iff_adj.mpr hx,dist_eq_one_iff_adj.mpr hy.symm] at t
  have := (hx.reachable.trans hy.symm.reachable).one_lt_dist_of_ne_of_not_adj ne g
  omega

lemma anchor {R H : F} {a : V} (h : shield G S B) (r : R ⊆ S)
    (ind : ∀ x ∈ R, ∀ y ∈ R, ¬G.Adj x y) (ax : ∀ x ∈ R, G.Adj x a)
    (small : H.card ≤ 1) (out : ∀ p ∈ H, p ∉ S ∧ p ∉ B)
    (near : ∀ p ∈ H, ∀ v ∈ B, G.dist a p ≤ G.dist v p) : gp G (H ∪ R) := by
  have sing := card_le_one.mp small
  have free : ∀ x ∈ R, ∀ p ∈ H, ¬G.Adj x p := fun x hx p hp e =>
    (h x (r hx) p e).elim (out p hp).1 (out p hp).2
  have edge : ∀ x ∈ H ∪ R, ∀ y ∈ H ∪ R, ¬G.Adj x y := by
    intro x hx y hy e
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact e.ne (sing _ hx _ hy)
    · exact free y hy x hx e.symm
    · exact free x hx y hy e
    · exact ind x hx y hy e
  have range : ∀ x ∈ R, ∀ p ∈ H, G.Reachable x p →
      G.dist a p ≤ G.dist x p ∧ G.dist x p ≤ G.dist a p + 1 := by
    intro x hx p hp g
    obtain ⟨w,e⟩ := g.exists_walk_length_eq_dist
    obtain ⟨v,hv,b⟩ := crossWalk h (out p hp).1 w (r hx)
    have t := (ax x hx).reachable.dist_triangle_left p
    rw [dist_eq_one_iff_adj.mpr (ax x hx)] at t
    exact ⟨(near p hp v hv).trans (b.trans_eq e),by omega⟩
  refine ⟨edge,?_⟩
  intro x hx y hy z hz xy yz xz g j eq
  have := g.one_lt_dist_of_ne_of_not_adj xy (edge x hx y hy)
  have := j.one_lt_dist_of_ne_of_not_adj yz (edge y hy z hz)
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hz with hz|hz
  · exact xz (sing _ hx _ hz)
  · have ry := (mem_union.mp hy).resolve_left (fun t => xy (sing _ hx _ t))
    have := range z hz x hx (g.trans j).symm
    have := range y ry x hx g.symm
    rw [SimpleGraph.dist_comm (u := x) (v := z),SimpleGraph.dist_comm (u := x) (v := y)] at eq
    omega
  · have ry := (mem_union.mp hy).resolve_left (fun t => yz (sing _ t _ hz))
    have := range x hx z hz (g.trans j)
    have := range y ry z hz j
    omega
  · have := two (ax x hx) (ax z hz) xz (ind x hx z hz)
    omega

-- Move one chosen vertex of each selected block to a common class. The other
-- vertices of that block are covered by the matching lemma.
lemma drain {D : Finset F} {H R : F} (b : blocks G D) (pick : F → V → Prop)
    (base : ∀ E ⊆ D, (∀ A ∈ E, ∀ y ∈ A, ¬pick A y) →
      L (U E ∪ R) + K (U E) ≤ (U E).card + B.card)
    (good : ∀ X : F, (∀ y ∈ X, ∃ A ∈ D, y ∈ A ∧ pick A y) →
      (∀ A ∈ D, ∀ x ∈ X, ∀ y ∈ X, x ∈ A → y ∈ A → x = y) → gp G (H ∪ X)) :
    L (H ∪ (U D ∪ R)) + K (U D) ≤ (U D).card + B.card + 1 := by
  induction D using Finset.strongInductionOn generalizing H with
  | _ D ih =>
    by_cases none : ∀ A ∈ D, ∀ y ∈ A, ¬pick A y
    · have := base D Subset.rfl none
      have := one (good ∅ (by simp) (by simp))
      rw [union_empty] at this
      have := sub (gp G) (show H ∪ (U D ∪ R) ⊆ H ∪ (U D ∪ R) from Subset.rfl)
      omega
    push Not at none
    obtain ⟨A,hA,y,hy,t⟩ := none
    let E := D.erase A
    have es : E ⊂ D := erase_ssubset hA
    have sep : apart G A (U E) := blocks.sep (by unfold E; rwa [insert_erase hA]) (notMem_erase _ _)
    have r := ih E es (H := insert y H) (b.mono es.1)
      (fun J j => base J (j.trans es.1)) (by
        intro X m u
        have q : ∀ x ∈ X, x ∈ U E := by
          intro x hx
          obtain ⟨C,hc,xc,_⟩ := m x hx
          exact mem_biUnion.mpr ⟨C,hc,xc⟩
        rw [insert_union,← union_insert]
        apply good
        · intro x hx
          rcases mem_insert.mp hx with rfl|hx
          · exact ⟨A,hA,hy,t⟩
          obtain ⟨C,hc,d,e⟩ := m x hx
          exact ⟨C,es.1 hc,d,e⟩
        · intro C hc x hx z hz xc zc
          by_cases ca : C = A
          · subst C
            have := sep.disj
            exact (mem_insert.mp hx).resolve_right (fun h => disjoint_left.mp this xc (q x h)) |>.trans
              ((mem_insert.mp hz).resolve_right (fun h => disjoint_left.mp this zc (q z h))).symm
          have yn : y ∉ C := disjoint_left.mp (b.2 A hA C hc (Ne.symm ca)).disj hy
          exact u C (mem_erase.mpr ⟨ca,hc⟩) x (by grind) z (by grind) xc zc)
    have eq : U D = A ∪ U E := by
      conv => lhs; rw [← insert_erase hA]
      simp [E]
    have j := matching (b.1 A hA).2.1 (b.1 A hA).2.2 hy
    rw [eq,plus sep,card_union_of_disjoint sep.disj]
    have := sub (gp G) (show H ∪ (A ∪ U E ∪ R) ⊆ A.erase y ∪ (insert y H ∪ (U E ∪ R)) by grind)
    omega

lemma assemble {D : Finset F} {H : F} (b : blocks G D) (h : shield G (U D) B)
    (sm : H.card ≤ 1) (out : ∀ p ∈ H, p ∉ U D ∧ p ∉ B) :
    L (H ∪ (U D ∪ B)) + K (U D) ≤ (U D).card + B.card + 1 := by
  have sep : ∀ A ∈ D, ∀ x ∈ A, ∀ y ∈ U D, y ∉ A → ¬G.Adj x y := by
    intro A ha x hx y hy n
    obtain ⟨C,hc,yc⟩ := mem_biUnion.mp hy
    exact (b.2 A ha C hc (by intro e; subst C; contradiction) x hx y yc).2
  induction B using Finset.strongInductionOn generalizing D H with
  | _ B ih =>
    by_cases ne : B.Nonempty
    · have choose : ∃ a ∈ B, ∀ p ∈ H, ∀ v ∈ B, G.dist a p ≤ G.dist v p := by
        by_cases j : H.Nonempty
        · obtain ⟨p,hp⟩ := j
          obtain ⟨a,ha,t⟩ := exists_min_image B (fun v => G.dist v p) ne
          exact ⟨a,ha,fun q hq => (card_le_one.mp sm _ hp _ hq) ▸ t⟩
        obtain ⟨a,ha⟩ := ne
        exact ⟨a,ha,by simp [not_nonempty_iff_eq_empty.mp j]⟩
      obtain ⟨a,ha,near⟩ := choose
      -- A vertex already in a block need not also be used as an anchor.
      by_cases inside : a ∈ U D
      · have sh : shield G (U D) (B.erase a) := by unfold shield at *; grind
        have := ih _ (erase_ssubset ha) b sh sm (by grind) sep
        rw [show U D ∪ B = U D ∪ B.erase a by ext; simp; grind]
        have := card_erase_lt_of_mem ha
        omega
      apply drain (B := B) b (fun _ y => G.Adj y a)
      · intro E es no
        have subu : U E ⊆ U D := biUnion_subset_biUnion_of_subset_left id es
        have sh : shield G (U E) (B.erase a) := by
          intro x hx y e
          obtain ⟨A,ha',xa⟩ := mem_biUnion.mp hx
          rcases h x (subu hx) y e with m|m
          · exact Or.inl (mem_biUnion.mpr ⟨A,ha',by_contra fun g => sep A (es ha') x xa y m g e⟩)
          · exact Or.inr (mem_erase.mpr ⟨fun t => no A ha' x xa (t ▸ e),m⟩)
        have r := ih _ (erase_ssubset ha) (H := {a}) (b.mono es) sh (by simp)
          (by intro p hp; obtain rfl := mem_singleton.mp hp
              exact ⟨fun g => inside (subu g),notMem_erase _ _⟩)
          (fun A t x m y u => sep A (es t) x m y (subu u))
        rw [show {a} ∪ (U E ∪ B.erase a) = U E ∪ B by ext; simp; grind] at r
        rw [Nat.add_assoc,card_erase_add_one ha] at r
        exact r
      · intro X m u
        apply anchor h (a := a) _ _ _ sm out near
        · intro x hx
          obtain ⟨A,t,g,_⟩ := m x hx
          exact mem_biUnion.mpr ⟨A,t,g⟩
        · intro x hx y hy e
          obtain ⟨A,t,g,_⟩ := m x hx
          obtain ⟨C,j,d,_⟩ := m y hy
          exact sep A t x g y (mem_biUnion.mpr ⟨C,j,d⟩) (fun ya => e.ne (u A t x hx y hy g ya)) e
        · intro x hx
          obtain ⟨_,_,_,d⟩ := m x hx
          exact d
    · rw [not_nonempty_iff_eq_empty.mp ne] at h ⊢
      apply drain (B := ∅) b (fun _ _ => True)
      · intro E es no
        have ee : E = ∅ := eq_empty_of_forall_notMem fun A ha => by
          obtain ⟨x,hx⟩ := (b.1 A (es ha)).1
          exact no A ha x hx trivial
        simp [ee]
        have u := cheap (gp G) ∅
        have v := cheap (clique G) ∅
        rw [card_empty] at u v
        omega
      · intro X m u
        have nr : ∀ x ∈ X, ∀ y ∈ H ∪ X, x ≠ y → ¬G.Reachable x y := by
          intro x hx y hy xy
          obtain ⟨A,t,g,_⟩ := m x hx
          have sh : shield G A ∅ := by
            intro v hv w e
            have j := h v (mem_biUnion.mpr ⟨A,t,hv⟩) w e
            exact Or.inl (by_contra fun n => sep A t v hv w (j.resolve_right (notMem_empty _)) n e)
          apply isolated sh g
          intro ya
          rcases mem_union.mp hy with hy|hy
          · exact (out y hy).1 (mem_biUnion.mpr ⟨A,t,ya⟩)
          exact xy (u A t x hx y hy g ya)
        have eq : ∀ x ∈ H ∪ X, ∀ y ∈ H ∪ X, G.Reachable x y → x = y := by
          intro x hx y hy r
          by_contra xy
          exact xy (card_le_one.mp sm _ ((mem_union.mp hx).resolve_right (fun g => nr x g y hy xy r))
            _ ((mem_union.mp hy).resolve_right (fun g => nr y g x hx (Ne.symm xy) r.symm)))
        exact ⟨fun x hx y hy e => e.ne (eq x hx y hy e.reachable),
          fun x hx y hy _ _ xy _ _ r => False.elim (xy (eq x hx y hy r))⟩

lemma gamma_bound (G : SimpleGraph V) : gamma G ≤ cost (gp G) univ := by
  obtain ⟨C,e,p,h⟩ := cover (gp G) univ
  have ex : ∀ x : V, ∃ a : C, x ∈ a.val := by
    intro x
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp (h (mem_univ x))
    exact ⟨⟨a,ha⟩,xa⟩
  choose f hf using ex
  let g := Fintype.equivFinOfCardEq (α := C) ((Fintype.card_coe C).trans e)
  refine Nat.sInf_le ⟨fun x => g (f x),?_,?_⟩
  · intro x y a eq
    have d := g.injective eq
    exact (p _ (f x).property).1 x (hf x) y (d.symm ▸ hf y) a
  · intro x y z xy yz xz e₁ e₂
    have d := g.injective e₁
    have j := g.injective e₂
    exact (p _ (f y).property).2 x (d ▸ hf x) y (hf y) z (j.symm ▸ hf z) xy yz xz

def short (G : SimpleGraph V) := ∀ x y, G.dist x y ≤ 3

lemma short_or (G : SimpleGraph V) : short G ∨ short Gᶜ := by
  by_cases q : ∀ a b, G.Adj a b → ∃ v, Gᶜ.Adj a v ∧ Gᶜ.Adj b v
  · right
    intro a b
    by_cases e : G.Adj a b
    · obtain ⟨v,g,h⟩ := q a b e
      have := g.reachable.dist_triangle_left b
      rw [dist_eq_one_iff_adj.mpr g,dist_eq_one_iff_adj.mpr h.symm] at this
      omega
    by_cases t : a = b
    · simp [t]
    rw [dist_eq_one_iff_adj.mpr (show Gᶜ.Adj a b from ⟨t,e⟩)]
    decide
  push Not at q
  obtain ⟨a,b,e,q⟩ := q
  have dom : ∀ x, ∃ v ∈ ({a,b} : F), G.Reachable x v ∧ G.dist x v ≤ 1 := by
    intro x
    by_cases xa : x = a
    · subst x; exact ⟨a,by simp,Reachable.rfl,by simp⟩
    by_cases xb : x = b
    · subst x; exact ⟨b,by simp,Reachable.rfl,by simp⟩
    by_cases g : G.Adj a x
    · exact ⟨a,by simp,g.symm.reachable,(dist_eq_one_iff_adj.mpr g.symm).le⟩
    have h : G.Adj b x := by by_contra j; exact q x ⟨Ne.symm xa,g⟩ ⟨Ne.symm xb,j⟩
    exact ⟨b,by simp,h.symm.reachable,(dist_eq_one_iff_adj.mpr h.symm).le⟩
  left
  intro x y
  obtain ⟨v,hv,r,i⟩ := dom x
  obtain ⟨w,hw,s,j⟩ := dom y
  have k : G.dist v w ≤ 1 := by
    simp at hv hw
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;>
      first | exact (dist_eq_one_iff_adj.mpr e).le | exact (dist_eq_one_iff_adj.mpr e.symm).le | simp
  have := r.dist_triangle_left y
  have := s.symm.dist_triangle_right v
  rw [SimpleGraph.dist_comm] at j
  omega

lemma mixed (G : SimpleGraph V) (q : short Gᶜ) : gamma G + gamma Gᶜ ≤ n + 1 := by
  obtain ⟨W,_,e,c⟩ := core G univ
  obtain ⟨D,b,rfl⟩ := splitCore c
  have t := assemble (H := ∅) (B := (univ \ U D)) b
    (by unfold shield; simp; grind) (by simp) (by simp)
  rw [empty_union,union_sdiff_of_subset (subset_univ _),add_comm (U D).card,
    card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin,e] at t
  obtain ⟨C,m,p,h⟩ := cover (clique G) univ
  have v : cost (gp Gᶜ) univ ≤ C.card := by
    apply upper _ h
    intro A ha
    have edge : ∀ x ∈ A, ∀ y ∈ A, ¬Gᶜ.Adj x y :=
      fun x hx y hy g => g.2 (p A ha x hx y hy g.ne)
    refine ⟨edge,?_⟩
    intro x hx y hy z hz xy yz _ r s
    have := r.one_lt_dist_of_ne_of_not_adj xy (edge x hx y hy)
    have := s.one_lt_dist_of_ne_of_not_adj yz (edge y hy z hz)
    have := q x z
    omega
  exact (Nat.add_le_add (gamma_bound G) ((gamma_bound Gᶜ).trans (v.trans_eq m))).trans t
end
end PositionBound

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) :
    gamma G + gamma Gᶜ ≤ n + 1 ∧ 4 * gamma G * gamma Gᶜ ≤ (n + 1)^2 := by
  have sum : gamma G + gamma Gᶜ ≤ n + 1 := by
    rcases PositionBound.short_or G with h|h
    · exact Nat.add_comm _ _ ▸ (by
        simpa using PositionBound.mixed Gᶜ (by simpa) :
          gamma Gᶜ + gamma G ≤ n + 1)
    · exact PositionBound.mixed G h
  refine ⟨sum,le_trans ?_ (Nat.pow_le_pow_left sum 2)⟩
  nlinarith [sq_nonneg ((gamma G : ℤ) - gamma Gᶜ)]
