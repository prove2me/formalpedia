-- Prove2me | solution 1 for BPQMLDPC.trajectory_law
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:27:12.305564+00:00
-- url     : https://prove2.me/submissions/16a79ef9-98a8-4e23-b969-8c17efc6dc57

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees
import Definitions.hex_e2.hex_a0.Def_BPQMLDPC_Circuit
import Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder
import Definitions.hex_41.hex_90.Def_BPQMLDPC_Ensembles

open BPQMLDPC
open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

namespace TrajLaw

/-! ### The group of coefficient trajectories -/

instance instCommGroupTrajD (q : ℕ) : (t : ℕ) → (D : DTree t) → CommGroup (TrajD q t D)
  | 0, _ => inferInstanceAs (CommGroup Unit)
  | t + 1, D => by
      haveI : ∀ D' : DTree t, CommGroup (TrajD q t D') := instCommGroupTrajD q t
      exact inferInstanceAs (CommGroup ((r : Fin (D.vdeg - 1)) → (s : Fin ((D.br r).1 - 1)) →
        (ZMod q)ˣ × TrajD q t ((D.br r).2 s)))

variable {q N m : ℕ}

lemma trajOf_mul (G : Tanner N m) (a b : G.VSock → (ZMod q)ˣ) :
    ∀ (t : ℕ) (e : G.VSock), trajOf G (a * b) t e = trajOf G a t e * trajOf G b t e
  | 0, _ => rfl
  | t + 1, e => by
      funext r s
      show (((a * b) ⟨e.1, skipIdx e.2 r⟩)⁻¹ * (a * b) (childSock G e r s),
          trajOf G (a * b) t (childSock G e r s)) =
        ((a ⟨e.1, skipIdx e.2 r⟩)⁻¹ * a (childSock G e r s), trajOf G a t (childSock G e r s)) *
        ((b ⟨e.1, skipIdx e.2 r⟩)⁻¹ * b (childSock G e r s), trajOf G b t (childSock G e r s))
      rw [trajOf_mul G a b t (childSock G e r s)]
      refine Prod.ext ?_ rfl
      simp only [Pi.mul_apply, Prod.fst_mul, mul_inv]
      ac_rfl

/-! ### Tree neighbourhoods -/

section tree

variable (G : Tanner N m)

lemma skipIdx_ne {d : ℕ} (o : Fin d) (r : Fin (d - 1)) : skipIdx o r ≠ o := by
  unfold skipIdx
  split_ifs with h
  · intro heq
    have := congrArg Fin.val heq
    simp only at this
    omega
  · intro heq
    have := congrArg Fin.val heq
    simp only at this
    omega

lemma varAt_root : ∀ (t : ℕ) (e : G.VSock), varAt G t e (VPosD.root t (degTree G t e)) = e.1
  | 0, _ => rfl
  | _ + 1, _ => rfl

variable {G}

lemma tree_child {t : ℕ} {e : G.VSock} (h : IsTreeNbhd G (t + 1) e)
    (r : Fin (G.degV e.1 - 1)) (s : Fin (G.degC (G.sock ⟨e.1, skipIdx e.2 r⟩).1 - 1)) :
    IsTreeNbhd G t (childSock G e r s) := by
  refine ⟨fun p p' hpp => ?_, fun p p' hpp => ?_⟩
  · have := h.1 (a₁ := VPosD.child (D := degTree G (t + 1) e) r s p)
      (a₂ := VPosD.child (D := degTree G (t + 1) e) r s p') hpp
    unfold VPosD.child at this
    have h2 := Option.some.inj this
    have h4 := eq_of_heq (Sigma.mk.inj h2).2
    exact eq_of_heq (Sigma.mk.inj h4).2
  · have := h.2 (a₁ := (show CPosD (t + 1) (degTree G (t + 1) e) from ⟨r, some ⟨s, p⟩⟩))
      (a₂ := (show CPosD (t + 1) (degTree G (t + 1) e) from ⟨r, some ⟨s, p'⟩⟩)) hpp
    have h2 := Option.some.inj (eq_of_heq (Sigma.mk.inj this).2)
    exact eq_of_heq (Sigma.mk.inj h2).2

lemma var_child_ne_root {t : ℕ} {e : G.VSock} (h : IsTreeNbhd G (t + 1) e)
    (r : Fin (G.degV e.1 - 1)) (s : Fin (G.degC (G.sock ⟨e.1, skipIdx e.2 r⟩).1 - 1))
    (p : VPosD t (degTree G t (childSock G e r s))) :
    varAt G t (childSock G e r s) p ≠ e.1 := by
  intro heq
  have := h.1 (a₁ := VPosD.child (D := degTree G (t + 1) e) r s p)
    (a₂ := VPosD.root (t + 1) (degTree G (t + 1) e)) heq
  exact Option.some_ne_none _ this

lemma var_child_inj {t : ℕ} {e : G.VSock} (h : IsTreeNbhd G (t + 1) e)
    {r r' : Fin (G.degV e.1 - 1)} {s : Fin (G.degC (G.sock ⟨e.1, skipIdx e.2 r⟩).1 - 1)}
    {s' : Fin (G.degC (G.sock ⟨e.1, skipIdx e.2 r'⟩).1 - 1)}
    {p : VPosD t (degTree G t (childSock G e r s))} {p' : VPosD t (degTree G t (childSock G e r' s'))}
    (heq : varAt G t (childSock G e r s) p = varAt G t (childSock G e r' s') p') :
    r = r' ∧ HEq s s' := by
  have := h.1 (a₁ := VPosD.child (D := degTree G (t + 1) e) r s p)
    (a₂ := VPosD.child (D := degTree G (t + 1) e) r' s' p') heq
  unfold VPosD.child at this
  have h2 := Option.some.inj this
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj h2
  refine ⟨rfl, ?_⟩
  have h4 := eq_of_heq h3
  exact heq_of_eq (Sigma.mk.inj h4).1

/-- The sockets on which the message along `c` depends: the sockets of the variable nodes of the
neighbourhood, except `c` itself. -/
def rel (G : Tanner N m) (t : ℕ) (c : G.VSock) : Set G.VSock :=
  {y | y ≠ c ∧ ∃ p, y.1 = varAt G t c p}

lemma down_mem_rel (t : ℕ) (e : G.VSock) (r : Fin (G.degV e.1 - 1)) :
    (⟨e.1, skipIdx e.2 r⟩ : G.VSock) ∈ rel G (t + 1) e := by
  refine ⟨fun heq => ?_, VPosD.root (t + 1) _, rfl⟩
  have h1 : (⟨e.1, skipIdx e.2 r⟩ : G.VSock) = ⟨e.1, e.2⟩ := heq
  exact skipIdx_ne e.2 r (eq_of_heq (Sigma.mk.inj h1).2)

lemma child_mem_rel {t : ℕ} {e : G.VSock} (h : IsTreeNbhd G (t + 1) e)
    (r : Fin (G.degV e.1 - 1)) (s : Fin (G.degC (G.sock ⟨e.1, skipIdx e.2 r⟩).1 - 1)) :
    childSock G e r s ∈ rel G (t + 1) e := by
  refine ⟨fun heq => ?_, VPosD.child (D := degTree G (t + 1) e) r s (VPosD.root t _), ?_⟩
  · have := var_child_ne_root h r s (VPosD.root t _)
    rw [varAt_root, heq] at this
    exact this rfl
  · show (childSock G e r s).1 = varAt G t (childSock G e r s) (VPosD.root t _)
    rw [varAt_root]

lemma rel_child_sub {t : ℕ} {e : G.VSock} (h : IsTreeNbhd G (t + 1) e)
    (r : Fin (G.degV e.1 - 1)) (s : Fin (G.degC (G.sock ⟨e.1, skipIdx e.2 r⟩).1 - 1)) :
    rel G t (childSock G e r s) ⊆ rel G (t + 1) e := by
  rintro y ⟨_, p, hp⟩
  refine ⟨fun heq => ?_, VPosD.child (D := degTree G (t + 1) e) r s p, hp⟩
  apply var_child_ne_root h r s p
  rw [← hp, heq]

/-- The message along `c` depends only on the coefficients of the sockets in `rel`. -/
lemma trajOf_local : ∀ (t : ℕ) (c : G.VSock), IsTreeNbhd G t c →
    ∀ a b : G.VSock → (ZMod q)ˣ, (∀ y ∈ rel G t c, a y = b y) → trajOf G a t c = trajOf G b t c
  | 0, _, _, _, _, _ => rfl
  | t + 1, c, h, a, b, hab => by
      funext r s
      show ((a ⟨c.1, skipIdx c.2 r⟩)⁻¹ * a (childSock G c r s), trajOf G a t (childSock G c r s)) =
        ((b ⟨c.1, skipIdx c.2 r⟩)⁻¹ * b (childSock G c r s), trajOf G b t (childSock G c r s))
      rw [hab _ (down_mem_rel t c r), hab _ (child_mem_rel h r s),
        trajOf_local t _ (tree_child h r s) a b (fun y hy => hab y (rel_child_sub h r s hy))]

/-- The coefficient vector equal to `u` at the socket `y0` and to `1` elsewhere. -/
def msg (G : Tanner N m) (y0 : G.VSock) (u : (ZMod q)ˣ) : G.VSock → (ZMod q)ˣ :=
  fun y => if y = y0 then u else 1

lemma msg_same (y0 : G.VSock) (u : (ZMod q)ˣ) : msg G y0 u y0 = u := by simp [msg]

lemma msg_ne {y0 y : G.VSock} (u : (ZMod q)ˣ) (h : y ≠ y0) : msg G y0 u y = 1 := by simp [msg, h]

/-- On a tree neighbourhood every coefficient trajectory is realised, by edge coefficients that are
trivial outside `rel`. -/
lemma trajOf_surj : ∀ (t : ℕ) (c : G.VSock), IsTreeNbhd G t c →
    ∀ x : TrajD q t (degTree G t c), ∃ a : G.VSock → (ZMod q)ˣ,
      trajOf G a t c = x ∧ ∀ y ∉ rel G t c, a y = 1
  | 0, _, _, _ => ⟨1, rfl, fun _ _ => rfl⟩
  | t + 1, c, h, x => by
      choose b hb using fun (r : Fin (G.degV c.1 - 1))
        (s : Fin (G.degC (G.sock ⟨c.1, skipIdx c.2 r⟩).1 - 1)) =>
          trajOf_surj t (childSock G c r s) (tree_child h r s) (x r s).2
      set a : G.VSock → (ZMod q)ˣ := (∏ r, ∏ s, b r s) *
        (∏ r, ∏ s, msg G (childSock G c r s) (x r s).1) with ha
      have happly : ∀ y, a y = (∏ r, ∏ s, b r s y) *
          (∏ r, ∏ s, msg G (childSock G c r s) (x r s).1 y) := by
        intro y
        rw [ha, Pi.mul_apply, Finset.prod_apply, Finset.prod_apply]
        simp only [Finset.prod_apply]
      -- the child up-edges are not in the other subtrees
      have hnot : ∀ r s r' s', childSock G c r s ∉ rel G t (childSock G c r' s') := by
        rintro r s r' s' ⟨hne, p, hp⟩
        have hp' : varAt G t (childSock G c r s) (VPosD.root t _) =
            varAt G t (childSock G c r' s') p := by rw [varAt_root]; exact hp
        obtain ⟨rfl, hs⟩ := var_child_inj h hp'
        exact hne (by rw [eq_of_heq hs])
      have hcs : ∀ r s r' s', childSock G c r s = childSock G c r' s' → r = r' ∧ HEq s s' := by
        intro r s r' s' heq
        have hp' : varAt G t (childSock G c r s) (VPosD.root t _) =
            varAt G t (childSock G c r' s') (VPosD.root t _) := by
          rw [varAt_root, varAt_root, heq]
        exact var_child_inj h hp'
      refine ⟨a, ?_, ?_⟩
      · refine funext (fun (r : Fin (G.degV c.1 - 1)) => funext
          (fun (s : Fin (G.degC (G.sock ⟨c.1, skipIdx c.2 r⟩).1 - 1)) => ?_))
        show ((a ⟨c.1, skipIdx c.2 r⟩)⁻¹ * a (childSock G c r s), trajOf G a t (childSock G c r s)) =
          x r s
        refine Prod.ext ?_ ?_
        · have h1 : a ⟨c.1, skipIdx c.2 r⟩ = 1 := by
            rw [happly]
            have hb1 : ∀ r' s', b r' s' ⟨c.1, skipIdx c.2 r⟩ = 1 := by
              intro r' s'
              refine (hb r' s').2 _ ?_
              rintro ⟨_, p, hp⟩
              exact var_child_ne_root h r' s' p hp.symm
            have hb2 : ∀ r' s', msg G (childSock G c r' s') (x r' s').1
                (⟨c.1, skipIdx c.2 r⟩ : G.VSock) = 1 := by
              intro r' s'
              refine msg_ne _ ?_
              intro heq
              have := var_child_ne_root h r' s' (VPosD.root t _)
              rw [varAt_root, ← heq] at this
              exact this rfl
            simp only [hb1, hb2, Finset.prod_const_one, mul_one]
          have h2 : a (childSock G c r s) = (x r s).1 := by
            rw [happly]
            have hb1 : ∀ r' s', b r' s' (childSock G c r s) = 1 :=
              fun r' s' => (hb r' s').2 _ (hnot r s r' s')
            simp only [hb1, Finset.prod_const_one, one_mul]
            rw [Fintype.prod_eq_single r]
            · rw [Fintype.prod_eq_single s]
              · exact msg_same _ _
              · intro s' hs'
                refine msg_ne _ ?_
                intro heq
                exact hs' (eq_of_heq (hcs r s r s' heq).2).symm
            · intro r' hr'
              refine Finset.prod_eq_one (fun s' _ => ?_)
              refine msg_ne _ ?_
              intro heq
              exact hr' (hcs r s r' s' heq).1.symm
          show (a ⟨c.1, skipIdx c.2 r⟩)⁻¹ * a (childSock G c r s) = (x r s).1
          rw [h1, h2, inv_one, one_mul]
        · show trajOf G a t (childSock G c r s) = (x r s).2
          rw [← (hb r s).1]
          refine trajOf_local t _ (tree_child h r s) a (b r s) (fun y hy => ?_)
          obtain ⟨hyne, p, hp⟩ := hy
          rw [happly]
          have hm : ∀ r' s', msg G (childSock G c r' s') (x r' s').1 y = 1 := by
            intro r' s'
            refine msg_ne _ ?_
            intro heq
            have hp' : varAt G t (childSock G c r s) p =
                varAt G t (childSock G c r' s') (VPosD.root t _) := by
              rw [varAt_root, ← heq, hp]
            obtain ⟨rfl, hs⟩ := var_child_inj h hp'
            have := eq_of_heq hs
            subst this
            exact hyne heq
          simp only [hm, Finset.prod_const_one, mul_one]
          rw [Fintype.prod_eq_single r]
          · rw [Fintype.prod_eq_single s]
            intro s' hs'
            refine (hb r s').2 _ ?_
            rintro ⟨_, p', hp'⟩
            have h3 : varAt G t (childSock G c r s) p = varAt G t (childSock G c r s') p' := by
              rw [← hp, ← hp']
            exact hs' (eq_of_heq (var_child_inj h h3).2).symm
          · intro r' hr'
            refine Finset.prod_eq_one (fun s' _ => ?_)
            refine (hb r' s').2 _ ?_
            rintro ⟨_, p', hp'⟩
            have h3 : varAt G t (childSock G c r s) p = varAt G t (childSock G c r' s') p' := by
              rw [← hp, ← hp']
            exact hr' (var_child_inj h h3).1.symm
      · intro y hy
        rw [happly]
        have hb1 : ∀ r' s', b r' s' y = 1 :=
          fun r' s' => (hb r' s').2 _ (fun hmem => hy (rel_child_sub h r' s' hmem))
        have hb2 : ∀ r' s', msg G (childSock G c r' s') (x r' s').1 y = 1 := by
          intro r' s'
          refine msg_ne _ ?_
          intro heq
          exact hy (heq ▸ child_mem_rel h r' s')
        simp only [hb1, hb2, Finset.prod_const_one, mul_one]

end tree

/-! ### Counting fibres of a surjective homomorphism -/

lemma fiber_mul_card {A B : Type*} [CommGroup A] [Fintype A] [CommGroup B] [Fintype B]
    [DecidableEq B] (f : A →* B) (hf : Function.Surjective f) (b : B) :
    (Finset.univ.filter fun a => f a = b).card * Fintype.card B = Fintype.card A := by
  have h1 : ∀ b', (Finset.univ.filter fun a => f a = b').card =
      (Finset.univ.filter fun a => f a = b).card :=
    fun b' => MonoidHom.card_fiber_eq_of_mem_range f (hf b') (hf b)
  have h2 := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset A))
    (t := (Finset.univ : Finset B)) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h2
  rw [h2, Finset.sum_congr rfl (fun b' _ => h1 b'), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-! ### The regular ensemble -/

lemma degTree_reg {N dv dc : ℕ} (σ : RegSample N dv dc) :
    ∀ (t : ℕ) (e : (regTanner σ).VSock), degTree (regTanner σ) t e = constTree dv dc t
  | 0, _ => rfl
  | t + 1, e => by
      show DTree.mk' dv (fun r => ⟨dc, fun s => degTree (regTanner σ) t (childSock (regTanner σ) e r s)⟩) =
        DTree.mk' dv (fun _ => ⟨dc, fun _ => constTree dv dc t⟩)
      exact congrArg (DTree.mk' dv) (funext fun r => congrArg (Sigma.mk dc)
        (funext fun s => degTree_reg σ t _))

lemma sigma_eq_iff {t : ℕ} {D D' : DTree t} (hD : D = D') (x : TrajD q t D) (y : TrajD q t D') :
    (⟨D, x⟩ : Σ D : DTree t, TrajD q t D) = ⟨D', y⟩ ↔ x = hD ▸ y := by
  subst hD
  constructor
  · intro h
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro h
    rw [h]

lemma sum_ite_eq_card {α : Type*} [Fintype α] {P Q : α → Prop} {dP : DecidablePred P}
    [DecidablePred Q] (h : ∀ a, P a ↔ Q a) :
    (∑ a, @ite ℝ (P a) (dP a) 1 0) = ((Finset.univ.filter Q).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hq : Q a
  · rw [if_pos ((h a).2 hq), if_pos hq]
  · rw [if_neg (fun hp => hq ((h a).1 hp)), if_neg hq]

lemma sum_ite_all {α : Type*} [Fintype α] {P : α → Prop} {dP : DecidablePred P} (h : ∀ a, P a) :
    (∑ a, @ite ℝ (P a) (dP a) 1 0) = (Fintype.card α : ℝ) := by
  rw [Finset.sum_congr rfl (fun a _ => if_pos (h a)), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

end TrajLaw

open TrajLaw

/-- arXiv:2609.05857v2, Section 6, p. 26 (law of the coefficient trajectory): in the regular
ensemble the event `i ∈ G_ℓ` depends only on the Tanner graph, and conditioned on it the normalized
coefficients of `N_ℓ(i)` are i.i.d. uniform on `[q] ∖ {0}`, so
`P{a_{ℓ,i} = a | i ∈ G_ℓ} = P{A_ℓ = a}` for every `a ∈ A_ℓ`; stated without division as
`P{i ∈ G_ℓ, (N_ℓ(i), a_{ℓ,i}) = (regular tree, a)} = P{i ∈ G_ℓ} / |A_ℓ|`. -/
theorem solution {q : ℕ} [NeZero q] (_hq : q.Prime) {N dv dc : ℕ} (_hdv : 2 ≤ dv)
    (_hdc : dv < dc) (ℓ : ℕ) (i : Fin N) (out : RegSample N dv dc → Fin N → Fin dv)
    (a₀ : RegTraj q dv dc ℓ) :
    regProb (q := q) (fun σ a => i ∈ goodSet (regTanner σ) ℓ (out σ) ∧
        (⟨degTree (regTanner σ) ℓ ⟨i, out σ i⟩, trajOf (regTanner σ) a ℓ ⟨i, out σ i⟩⟩ :
          Σ D : DTree ℓ, TrajD q ℓ D) = ⟨constTree dv dc ℓ, a₀⟩) =
      regProb (q := q) (fun σ _ => i ∈ goodSet (regTanner σ) ℓ (out σ)) /
        (Fintype.card (RegTraj q dv dc ℓ) : ℝ) := by
  classical
  have hK : (Fintype.card (RegTraj q dv dc ℓ) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (RegTraj q dv dc ℓ) := Fintype.card_pos_iff.mpr ⟨1⟩
    exact_mod_cast this.ne'
  unfold regProb regAvg
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases hi : i ∈ goodSet (regTanner σ) ℓ (out σ)
  · have htree : IsTreeNbhd (regTanner σ) ℓ ⟨i, out σ i⟩ := by
      simpa [goodSet] using hi
    have hD := degTree_reg σ ℓ ⟨i, out σ i⟩
    have hiff : ∀ a : RegCoef q N dv,
        (i ∈ goodSet (regTanner σ) ℓ (out σ) ∧
          (⟨degTree (regTanner σ) ℓ ⟨i, out σ i⟩, trajOf (regTanner σ) a ℓ ⟨i, out σ i⟩⟩ :
            Σ D : DTree ℓ, TrajD q ℓ D) = ⟨constTree dv dc ℓ, a₀⟩) ↔
          trajOf (regTanner σ) a ℓ ⟨i, out σ i⟩ = hD ▸ a₀ := by
      intro a
      rw [sigma_eq_iff hD]
      exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
    refine (sum_ite_eq_card (Q := fun a : RegCoef q N dv =>
      trajOf (regTanner σ) a ℓ ⟨i, out σ i⟩ = hD ▸ a₀) hiff).trans ?_
    refine Eq.trans ?_ (congrArg (fun z : ℝ => z / (Fintype.card (RegTraj q dv dc ℓ) : ℝ))
      (sum_ite_all (fun _ => hi))).symm
    let φ : ((regTanner σ).VSock → (ZMod q)ˣ) →* TrajD q ℓ (degTree (regTanner σ) ℓ ⟨i, out σ i⟩) :=
      MonoidHom.mk' (fun a => trajOf (regTanner σ) a ℓ ⟨i, out σ i⟩)
        (fun a b => trajOf_mul (regTanner σ) a b ℓ ⟨i, out σ i⟩)
    have hsurj : Function.Surjective φ := by
      intro x
      obtain ⟨a, ha, _⟩ := trajOf_surj ℓ _ htree x
      exact ⟨a, ha⟩
    have hcard := fiber_mul_card φ hsurj (hD ▸ a₀)
    have hKD : Fintype.card (TrajD q ℓ (degTree (regTanner σ) ℓ ⟨i, out σ i⟩)) =
        Fintype.card (RegTraj q dv dc ℓ) := by
      rw [hD]
    rw [hKD] at hcard
    rw [eq_div_iff hK]
    norm_cast
  · simp [hi]
