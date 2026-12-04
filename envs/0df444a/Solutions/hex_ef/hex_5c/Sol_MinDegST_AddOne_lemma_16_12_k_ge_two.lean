-- Prove2me | solution 1 for MinDegST.AddOne.lemma_16_12_k_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:35:47.336705+00:00
-- url     : https://prove2.me/submissions/3b61b1e5-c430-40fb-9369-79abe1a7b82e

import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules

section
set_option autoImplicit false

open Classical

namespace MinDegST.AddOne.Dev.L1612

variable {n : ℕ}

def Conn (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p : F.Walk u v, ∀ a ∈ p.support, a ∈ S

lemma mem_pathVerts {F : SimpleGraph (Fin n)} {x y v : Fin n} :
    v ∈ pathVerts F x y ↔ ∃ p : F.Walk x y, p.IsPath ∧ v ∈ p.support := by
  simp [pathVerts]

lemma path_sub_walk {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {u v : Fin n}
    {p q : F.Walk u v} (hp : p.IsPath) : ∀ a ∈ p.support, a ∈ q.support := by
  classical
  intro a ha
  have h : (⟨p, hp⟩ : F.Path u v) = q.toPath := hF.path_unique _ _
  have h' : p = (q.toPath : F.Walk u v) := congrArg Subtype.val h
  rw [h'] at ha
  exact SimpleGraph.Walk.support_toPath_subset q ha

lemma pathVerts_sub_conn {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {S : Finset (Fin n)}
    (hS : Conn F S) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) : pathVerts F u v ⊆ S := by
  intro a ha
  obtain ⟨p, hp, hap⟩ := mem_pathVerts.1 ha
  obtain ⟨q, hq⟩ := hS u hu v hv
  exact hq a (path_sub_walk hF hp a hap)

lemma conn_of_center {F : SimpleGraph (Fin n)} {S : Finset (Fin n)} (c : Fin n)
    (h : ∀ u ∈ S, ∃ p : F.Walk u c, ∀ a ∈ p.support, a ∈ S) : Conn F S := by
  intro u hu v hv
  obtain ⟨p, hp⟩ := h u hu
  obtain ⟨q, hq⟩ := h v hv
  refine ⟨p.append q.reverse, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  exact ha.elim (hp a) (hq a)

lemma conn_reach (F H : SimpleGraph (Fin n)) (hHF : H ≤ F) (x : Fin n) (S : Finset (Fin n))
    (hS : ∀ v, v ∈ S ↔ H.Reachable x v) : Conn F S := by
  classical
  refine conn_of_center x (fun u hu => ?_)
  obtain ⟨p⟩ := ((hS u).1 hu).symm
  refine ⟨p.mapLe hHF, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at ha
  exact (hS a).2 (((hS u).1 hu).trans ⟨p.takeUntil a ha⟩)

lemma conn_verts (F : SimpleGraph (Fin n)) (μ : Molecule n) : Conn F (μ.verts F) := by
  cases μ with
  | normal x y =>
    exact conn_reach F (F.deleteEdges {s(x, y)}) (SimpleGraph.deleteEdges_le _) x _ (fun v => by simp [Molecule.verts])
  | special r =>
    exact conn_reach F F le_rfl r _ (fun v => by simp [Molecule.verts])

lemma conn_pathVerts {F : SimpleGraph (Fin n)} (x y : Fin n) : F.IsAcyclic → Conn F (pathVerts F x y) := by
  classical
  intro hF u hu v hv
  obtain ⟨p, hp, hup⟩ := mem_pathVerts.1 hu
  have hvp : v ∈ p.support := by
    obtain ⟨p', hp', hvp'⟩ := mem_pathVerts.1 hv
    exact path_sub_walk hF hp' v hvp'
  refine ⟨(p.takeUntil u hup).reverse.append (p.takeUntil v hvp), fun a ha => ?_⟩
  refine mem_pathVerts.2 ⟨p, hp, ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  rcases ha with ha | ha
  · exact p.support_takeUntil_subset hup ha
  · exact p.support_takeUntil_subset hvp ha

def Inv (F : SimpleGraph (Fin n)) (k : ℕ) (T : Finset (Fin n)) (Q : Finset (Finset (Fin n))) : Prop :=
  (∀ R ∈ Q, R ⊆ T ∧ Conn F R ∧ R.Nonempty) ∧
  (∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R') ∧
  (∀ u ∈ T, Slack k F u → ∃ R ∈ Q, u ∈ R)

lemma inv_init (F : SimpleGraph (Fin n)) (k : ℕ) (T : Finset (Fin n)) :
    Inv F k T (regionInit k F T) := by
  classical
  have hm : ∀ R, R ∈ regionInit k F T ↔ ∃ u, (u ∈ T ∧ Slack k F u) ∧ {u} = R := by
    intro R; simp [regionInit]
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨u, ⟨hu, _⟩, rfl⟩ := (hm R).1 hR
    refine ⟨by simpa using hu, ?_, Finset.singleton_nonempty u⟩
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst a; subst b
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · intro R hR R' hR' a ha ha'
    obtain ⟨u, _, rfl⟩ := (hm R).1 hR
    obtain ⟨u', _, rfl⟩ := (hm R').1 hR'
    rw [Finset.mem_singleton] at ha ha'
    rw [← ha, ← ha']
  · intro u hu hs
    exact ⟨{u}, (hm _).2 ⟨u, ⟨hu, hs⟩, rfl⟩, by simp⟩

lemma inv_step {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {T : Finset (Fin n)}
    (hT : Conn F T) {Q Q' : Finset (Finset (Fin n))} (h : Inv F k T Q) (hs : RegionStep G F Q Q') :
    Inv F k T Q' := by
  classical
  obtain ⟨x, y, R1, R2, h1, h2, _, hx, hy, _, rfl⟩ := hs
  obtain ⟨hA, hB, hC⟩ := h
  have hxT : x ∈ T := (hA R1 h1).1 hx
  have hyT : y ∈ T := (hA R2 h2).1 hy
  set P := pathVerts F x y with hP
  set U := (Q.filter fun R => (R ∩ P).Nonempty).biUnion id ∪ P with hU
  have hPT : P ⊆ T := pathVerts_sub_conn hF hT hxT hyT
  have hPc : Conn F P := conn_pathVerts x y hF
  have hxP : x ∈ P := by
    obtain ⟨q, _⟩ := hT x hxT y hyT
    exact mem_pathVerts.2 ⟨(q.toPath : F.Walk x y), q.toPath.2, SimpleGraph.Walk.start_mem_support _⟩
  have hmemU : ∀ a, a ∈ U ↔ (∃ R ∈ Q, (R ∩ P).Nonempty ∧ a ∈ R) ∨ a ∈ P := by
    intro a
    simp only [hU, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, id]
    constructor
    · rintro (⟨R, ⟨h1, h2⟩, h3⟩ | h)
      exacts [Or.inl ⟨R, h1, h2, h3⟩, Or.inr h]
    · rintro (⟨R, h1, h2, h3⟩ | h)
      exacts [Or.inl ⟨R, ⟨h1, h2⟩, h3⟩, Or.inr h]
  have hUc : Conn F U := by
    refine conn_of_center x (fun u hu => ?_)
    have fromP : ∀ b ∈ P, ∃ p : F.Walk b x, ∀ a ∈ p.support, a ∈ U := by
      intro b hb
      obtain ⟨p, hp⟩ := hPc b hb x hxP
      exact ⟨p, fun a ha => (hmemU a).2 (Or.inr (hp a ha))⟩
    rcases (hmemU u).1 hu with ⟨R, hR, hne, huR⟩ | huP
    · obtain ⟨b, hb⟩ := hne
      rw [Finset.mem_inter] at hb
      obtain ⟨p, hp⟩ := (hA R hR).2.1 u huR b hb.1
      obtain ⟨q, hq⟩ := fromP b hb.2
      refine ⟨p.append q, fun a ha => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 ha with ha | ha
      · exact (hmemU a).2 (Or.inl ⟨R, hR, ⟨b, Finset.mem_inter.2 hb⟩, hp a ha⟩)
      · exact hq a ha
    · exact fromP u huP
  have hUT : U ⊆ T := by
    intro a ha
    rcases (hmemU a).1 ha with ⟨R, hR, _, haR⟩ | haP
    exacts [(hA R hR).1 haR, hPT haP]
  have hdis : ∀ R ∈ Q, ¬ (R ∩ P).Nonempty → ∀ a ∈ U, a ∈ R → False := by
    intro R hR hne a haU haR
    rcases (hmemU a).1 haU with ⟨R', hR', hne', haR'⟩ | haP
    · have := hB R' hR' R hR a haR' haR
      exact hne (this ▸ hne')
    · exact hne ⟨a, Finset.mem_inter.2 ⟨haR, haP⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    rcases Finset.mem_insert.1 hR with rfl | hR
    · exact ⟨hUT, hUc, ⟨x, (hmemU x).2 (Or.inr hxP)⟩⟩
    · exact hA R (Finset.mem_filter.1 hR).1
  · intro R hR R' hR' a ha ha'
    rcases Finset.mem_insert.1 hR with h | h <;> rcases Finset.mem_insert.1 hR' with h' | h'
    · rw [h, h']
    · rw [h] at ha
      exact (hdis R' (Finset.mem_filter.1 h').1 (Finset.mem_filter.1 h').2 a ha ha').elim
    · rw [h'] at ha'
      exact (hdis R (Finset.mem_filter.1 h).1 (Finset.mem_filter.1 h).2 a ha' ha).elim
    · exact hB R (Finset.mem_filter.1 h).1 R' (Finset.mem_filter.1 h').1 a ha ha'
  · intro u hu hs
    obtain ⟨R, hR, huR⟩ := hC u hu hs
    by_cases hne : (R ∩ P).Nonempty
    · exact ⟨U, Finset.mem_insert_self _ _, (hmemU u).2 (Or.inl ⟨R, hR, hne, huR⟩)⟩
    · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hR, hne⟩), huR⟩

structure RegFacts (F : SimpleGraph (Fin n)) (k : ℕ) (M : Finset (Molecule n))
    (Q : Finset (Finset (Fin n))) : Prop where
  mol : ∀ R ∈ Q, ∃ μ ∈ M, R ⊆ μ.verts F
  conn : ∀ R ∈ Q, Conn F R
  nonempty : ∀ R ∈ Q, R.Nonempty
  disj : ∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R'
  slack : ∀ μ ∈ M, ∀ u ∈ μ.verts F, Slack k F u → ∃ R ∈ Q, u ∈ R

lemma regFacts {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {M : Finset (Molecule n)}
    {Q : Finset (Finset (Fin n))} (hM : IsMolDecomp F M) (h : IsRegionsOf G F k M Q) :
    RegFacts F k M Q := by
  classical
  obtain ⟨Qm, hQm, rfl⟩ := h
  have hinv : ∀ μ ∈ M, Inv F k (μ.verts F) (Qm μ) := by
    intro μ hμ
    have h := (hQm μ hμ).1
    generalize Qm μ = Z at h ⊢
    induction h with
    | refl => exact inv_init _ _ _
    | tail _ hs ih => exact inv_step hF (conn_verts F μ) ih hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ⟨μ, hμ, ((hinv μ hμ).1 R h).1⟩
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ((hinv μ hμ).1 R h).2.1
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ((hinv μ hμ).1 R h).2.2
  · intro R hR R' hR' a ha ha'
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    obtain ⟨ν, hν, h'⟩ := Finset.mem_biUnion.1 hR'
    have hμν : μ = ν := by
      by_contra hne
      exact Finset.disjoint_left.1 (hM.2.1 μ hμ ν hν hne)
        (((hinv μ hμ).1 R h).1 ha) (((hinv ν hν).1 R' h').1 ha')
    subst hμν
    exact (hinv μ hμ).2.1 R h R' h' a ha ha'
  · intro μ hμ u hu hs
    obtain ⟨R, hR, huR⟩ := (hinv μ hμ).2.2 u hu hs
    exact ⟨R, Finset.mem_biUnion.2 ⟨μ, hμ, hR⟩, huR⟩

/-- Parent structure of a spanning tree rooted at a leaf, and exit edges of the regions. -/
lemma tree_exits (T : SimpleGraph (Fin n)) (hT : T.IsTree) (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v, deg T v ≤ k) (hn : 2 ≤ n) (Q : Finset (Finset (Fin n)))
    (hne : ∀ R ∈ Q, R.Nonempty) (hdisj : ∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R')
    (hQ : Q.Nonempty) :
    ∃ Rbad ∈ Q, ∃ (r : Fin n) (x y : Finset (Fin n) → Fin n),
      (∀ R ∈ Q, R ≠ Rbad → x R ∈ R ∧ y R ∉ R ∧ T.Adj (x R) (y R) ∧
        T.dist r (y R) + 1 = T.dist r (x R)) ∧
      (∀ (u : Fin n) (S : Finset (Fin n)), (∀ v ∈ S, T.Adj u v ∧ T.dist r v = T.dist r u + 1) →
        S.card ≤ k - 1) := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hr1 : deg T r = 1 := by
    rw [← hr, ← SimpleGraph.card_neighborFinset_eq_degree]
    unfold deg
    congr 1
    ext w
    simp
  have hrb : ∃ Rbad ∈ Q, ∀ R ∈ Q, R ≠ Rbad → r ∉ R := by
    by_cases h : ∃ R ∈ Q, r ∈ R
    · obtain ⟨R0, h0, hr0⟩ := h
      exact ⟨R0, h0, fun R hR hne' hrR => hne' (hdisj R hR R0 h0 r hrR hr0)⟩
    · obtain ⟨R0, h0⟩ := hQ
      exact ⟨R0, h0, fun R hR _ hrR => h ⟨R, hR, hrR⟩⟩
  obtain ⟨Rbad, hbad, hrbad⟩ := hrb
  have par : ∀ u : Fin n, u ≠ r → ∃ w, T.Adj u w ∧ T.dist r w + 1 = T.dist r u := by
    intro u hu
    obtain ⟨p, hp⟩ := (hT.isConnected.preconnected u r).exists_walk_length_eq_dist
    cases p with
    | nil => exact (hu rfl).elim
    | @cons _ w _ h q =>
      refine ⟨w, h, ?_⟩
      have h1 : T.dist w r ≤ q.length := SimpleGraph.dist_le q
      have h2 : T.dist u r ≤ T.dist u w + T.dist w r := hT.isConnected.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at h2
      rw [SimpleGraph.Walk.length_cons] at hp
      rw [SimpleGraph.dist_comm (u := r), SimpleGraph.dist_comm (u := r)]
      omega
  have hex : ∀ R : Finset (Fin n), ∃ xy : Fin n × Fin n, R ∈ Q → R ≠ Rbad →
      xy.1 ∈ R ∧ xy.2 ∉ R ∧ T.Adj xy.1 xy.2 ∧ T.dist r xy.2 + 1 = T.dist r xy.1 := by
    intro R
    by_cases h : R ∈ Q ∧ R ≠ Rbad
    · obtain ⟨a, ha, hmin⟩ := R.exists_min_image (fun v => T.dist r v) (hne R h.1)
      have har : a ≠ r := fun e => hrbad R h.1 h.2 (e ▸ ha)
      obtain ⟨w, hw, hd⟩ := par a har
      refine ⟨(a, w), fun _ _ => ⟨ha, fun hwR => ?_, hw, hd⟩⟩
      have : T.dist r a ≤ T.dist r w := hmin w hwR
      have hd' : T.dist r w + 1 = T.dist r a := hd
      omega
    · exact ⟨(r, r), fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose g hg using hex
  refine ⟨Rbad, hbad, r, fun R => (g R).1, fun R => (g R).2, hg, ?_⟩
  intro u S hS
  have hsub : S ⊆ Finset.univ.filter (fun w => T.Adj u w) := by
    intro v hv
    simpa using (hS v hv).1
  by_cases hu : u = r
  · have := Finset.card_le_card hsub
    have h1 : (Finset.univ.filter (fun w => T.Adj u w)).card = 1 := by
      subst hu; exact hr1
    omega
  · obtain ⟨w, hw, hd⟩ := par u hu
    have hwS : w ∉ S := by
      intro h
      have := (hS w h).2
      omega
    have : insert w S ⊆ Finset.univ.filter (fun w => T.Adj u w) :=
      Finset.insert_subset (by simpa using hw) hsub
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem hwS] at this
    have : (Finset.univ.filter (fun w => T.Adj u w)).card ≤ k := hdeg u
    omega

lemma numComp_le (F : SimpleGraph (Fin n)) : numComponents F ≤ n := by
  have := Nat.card_le_card_of_surjective F.connectedComponentMk
    (fun c => c.exists_rep)
  simpa [numComponents] using this

lemma exists_special (F : SimpleGraph (Fin n)) (k : ℕ) (M : Finset (Molecule n))
    (hf : 2 ≤ numComponents F)
    (hM : IsThetaDecomp F k ⌈(10 * n : ℝ) / (numComponents F : ℝ)⌉₊ M) :
    ∃ r, Molecule.special r ∈ M := by
  classical
  set f := numComponents F with hfdef
  set θ := ⌈(10 * n : ℝ) / (f : ℝ)⌉₊ with hθ
  have hfn : f ≤ n := numComp_le F
  suffices ∃ v : Fin n, ((Molecule.special v).verts F).card ≤ 2 * θ by
    obtain ⟨v, hv⟩ := this
    obtain ⟨r, hr, _⟩ := hM.2.1 v hv
    exact ⟨r, hr⟩
  by_contra h
  push Not at h
  have hn : 0 < n := by omega
  have h10 : 10 * n ≤ θ * f := by
    have h1 : (10 * n : ℝ) / (f : ℝ) ≤ θ := Nat.le_ceil _
    have h2 : (0 : ℝ) < f := by exact_mod_cast (by omega : 0 < f)
    rw [div_le_iff₀ h2] at h1
    exact_mod_cast h1
  have key : f * (2 * θ + 1) ≤ n := by
    have : ∀ c : F.ConnectedComponent,
        2 * θ + 1 ≤ (Finset.univ.filter fun v => F.connectedComponentMk v = c).card := by
      intro c
      obtain ⟨v, rfl⟩ := c.exists_rep
      have := h v
      refine Nat.le_trans this (Finset.card_le_card (fun w hw => ?_))
      simp [Molecule.verts] at hw ⊢
      exact (SimpleGraph.ConnectedComponent.sound hw).symm
    have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset F.ConnectedComponent)) (f := F.connectedComponentMk)
      (fun _ _ => Finset.mem_univ _)
    have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset F.ConnectedComponent))
      (fun c _ => this c)
    rw [← hsum] at h2
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin] at h2
    have h3 : Fintype.card F.ConnectedComponent = f := by
      rw [hfdef, numComponents, Nat.card_eq_fintype_card]
    rwa [h3] at h2
  have : f * (2 * θ + 1) = 2 * (θ * f) + f := by ring
  omega

end MinDegST.AddOne.Dev.L1612

namespace MinDegST.AddOne

open Dev.L1612 in
theorem chk_lemma_16_12_k_ge_two (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) (F : SimpleGraph (Fin n))
    (M : Finset (Molecule n)) (𝓡 : Finset (Finset (Fin n))) (Tstar : SimpleGraph (Fin n))
    (hk2 : 2 ≤ k) (hG : G.Connected) (hT : IsSpanningTree G Tstar) (hTk : ∀ v, deg Tstar v ≤ k)
    (hF : IsForestOf G F) (hfeas : Feasible k F) (hf : 2 ≤ numComponents F)
    (hM : IsThetaDecomp F k ⌈(10 * n : ℝ) / (numComponents F : ℝ)⌉₊ M)
    (h𝓡 : IsRegionsOf G F k M 𝓡) :
    ∃ Fgui : SimpleGraph (Fin n), Fgui ≤ Tstar ∧ ∃ Rbad ∈ 𝓡,
      (∀ R ∈ 𝓡, R ≠ Rbad → ∃ x y, Fgui.Adj x y ∧ x ∈ R ∧ y ∉ R) ∧
      ∀ u, (deg Fgui u : ℤ) ≤ (k : ℤ) - 1 := by
  classical
  have hQ : RegFacts F k M 𝓡 := regFacts hF.2 hM.1 h𝓡
  have hQne : 𝓡.Nonempty := by
    obtain ⟨r, hr⟩ := exists_special F k M hf hM
    obtain ⟨R, hR, _⟩ := hQ.slack _ hr r (by simp [Molecule.verts]) (hM.2.2.2.1 r hr)
    exact ⟨R, hR⟩
  have hn : 2 ≤ n := le_trans hf (numComp_le F)
  obtain ⟨Rbad, hbad, r, x, y, hxy, hch⟩ :=
    tree_exits Tstar hT.2 k hk2 hTk hn 𝓡 hQ.nonempty hQ.disj hQne
  set d : Fin n → ℕ := fun v => Tstar.dist r v with hd
  set par : Fin n → Fin n := fun u =>
    if h : ∃ R, R ∈ 𝓡 ∧ R ≠ Rbad ∧ x R = u then y (Classical.choose h) else u with hpar
  set X : Fin n → Prop := fun u => ∃ R, R ∈ 𝓡 ∧ R ≠ Rbad ∧ x R = u with hX
  have par_spec : ∀ u, X u → Tstar.Adj u (par u) ∧ d (par u) + 1 = d u := by
    intro u hu
    have hu' : ∃ R, R ∈ 𝓡 ∧ R ≠ Rbad ∧ x R = u := hu
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hu'
    have := hxy _ h1 h2
    have e : par u = y (Classical.choose hu') := by simp only [hpar, dif_pos hu']
    rw [e]
    rw [h3] at this
    exact ⟨this.2.2.1, this.2.2.2⟩
  have par_x : ∀ R ∈ 𝓡, R ≠ Rbad → par (x R) = y R := by
    intro R hR hne
    have h : ∃ R', R' ∈ 𝓡 ∧ R' ≠ Rbad ∧ x R' = x R := ⟨R, hR, hne, rfl⟩
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
    have e : Classical.choose h = R := by
      refine hQ.disj _ h1 R hR (x R) ?_ (hxy R hR hne).1
      have := (hxy _ h1 h2).1
      rwa [h3] at this
    simp only [hpar, dif_pos h, e]
  -- the surviving edges
  have wf : WellFounded (fun v u : Fin n => d u < d v) := by
    have : IsTrans (Fin n) (fun v u : Fin n => d u < d v) := ⟨fun a b c h1 h2 => by omega⟩
    have : Std.Irrefl (fun v u : Fin n => d u < d v) := ⟨fun a h => by omega⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have : ∃ keep : Fin n → Prop, ∀ u, keep u ↔
      X u ∧ (Finset.univ.filter fun v => X v ∧ par v = u ∧ keep v).card < k - 1 := by
    let step : (u : Fin n) → ((v : Fin n) → d u < d v → Prop) → Prop := fun u rec =>
      X u ∧ (Finset.univ.filter fun v => X v ∧ par v = u ∧ ∃ h : d u < d v, rec v h).card < k - 1
    refine ⟨wf.fix step, fun u => ?_⟩
    conv_lhs => rw [wf.fix_eq]
    have : (Finset.univ.filter fun v => X v ∧ par v = u ∧ ∃ _h : d u < d v, wf.fix step v) =
        (Finset.univ.filter fun v => X v ∧ par v = u ∧ wf.fix step v) := by
      refine Finset.filter_congr (fun v _ => ?_)
      constructor
      · rintro ⟨h1, h2, _, h3⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have := (par_spec v h1).2
        rw [h2] at this
        exact ⟨h1, h2, by omega, h3⟩
    show (X u ∧ _) ↔ _
    rw [this]
  obtain ⟨keep, hkeep⟩ := this
  set H : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun a b => keep a ∧ b = par a) with hH
  set C : Fin n → Finset (Fin n) := fun u =>
    Finset.univ.filter fun v => X v ∧ par v = u ∧ keep v with hC
  have hCcard : ∀ u, (C u).card ≤ k - 1 := by
    intro u
    refine hch u (C u) (fun v hv => ?_)
    simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have := par_spec v hv.1
    rw [hv.2.1] at this
    exact ⟨this.1.symm, this.2.symm⟩
  have kX : ∀ a, keep a → X a := fun a h => ((hkeep a).1 h).1
  have adj_keep : ∀ a, keep a → H.Adj a (par a) := by
    intro a ha
    refine ⟨?_, Or.inl ⟨ha, rfl⟩⟩
    exact (par_spec a (kX a ha)).1.ne
  refine ⟨H, ?_, Rbad, hbad, ?_, ?_⟩
  · intro a b h
    rcases h.2 with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · exact (par_spec a (kX a hk)).1
    · exact (par_spec b (kX b hk)).1.symm
  · intro R hR hne
    have hx := hxy R hR hne
    have hXx : X (x R) := ⟨R, hR, hne, rfl⟩
    by_cases hk : keep (x R)
    · refine ⟨x R, y R, ?_, hx.1, hx.2.1⟩
      rw [← par_x R hR hne]
      exact adj_keep _ hk
    · have : ¬ (C (x R)).card < k - 1 := fun h => hk ((hkeep _).2 ⟨hXx, h⟩)
      have : (C (x R)).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨v, hv⟩ := this
      simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨hXv, hpv, hkv⟩ := hv
      refine ⟨x R, v, ?_, hx.1, fun hvR => ?_⟩
      · rw [← hpv]
        exact (adj_keep v hkv).symm
      · obtain ⟨R', hR', hne', hxR'⟩ := hXv
        have hvR' : v ∈ R' := hxR' ▸ (hxy R' hR' hne').1
        have e := hQ.disj R' hR' R hR v hvR' hvR
        subst e
        have h1 := (par_spec v ⟨R', hR', hne', hxR'⟩).2
        rw [hpv, hxR'] at h1
        omega
  · intro u
    have h1 : deg H u ≤ k - 1 := by
      have hsub : (Finset.univ.filter fun w => H.Adj u w) ⊆
          C u ∪ (if keep u then {par u} else ∅) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [Finset.mem_union]
        rcases hw.2 with ⟨hk, rfl⟩ | ⟨hk, e⟩
        · right
          simp [hk]
        · left
          simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨kX w hk, e.symm, hk⟩
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have e : deg H u = (Finset.univ.filter fun w => H.Adj u w).card := by
        unfold deg
        congr
      rw [e]
      by_cases hk : keep u
      · rw [if_pos hk, Finset.card_singleton] at h2
        have : (C u).card < k - 1 := ((hkeep u).1 hk).2
        omega
      · rw [if_neg hk, Finset.card_empty] at h2
        have := hCcard u
        omega
    omega

end MinDegST.AddOne

end

theorem solution : type_of% @MinDegST.AddOne.chk_lemma_16_12_k_ge_two := @MinDegST.AddOne.chk_lemma_16_12_k_ge_two
