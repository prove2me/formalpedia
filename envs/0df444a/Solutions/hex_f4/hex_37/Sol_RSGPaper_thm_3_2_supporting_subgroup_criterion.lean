-- Prove2me | solution 1 for RSGPaper.thm_3_2_supporting_subgroup_criterion
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T00:51:10.077361+00:00
-- url     : https://prove2.me/submissions/1919a73d-a372-4153-b4d9-5b86539af930

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Tactic.Group

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.Thm32

open RSGPaper

variable {V : Type} (G : SimpleGraph V)

/-! ### The action of automorphisms on indices -/

lemma edgeImage_val (f : GraphAut G) (e : G.edgeSet) :
    (edgeImage G f e).val = Sym2.map f.val e.val := rfl

lemma act_inl (f : GraphAut G) (v : V) : act G f (.inl v) = .inl (f.val v) := rfl

lemma act_inr (f : GraphAut G) (e : G.edgeSet) : act G f (.inr e) = .inr (edgeImage G f e) := rfl

lemma edgeImage_mul (f g : GraphAut G) (e : G.edgeSet) :
    edgeImage G (f * g) e = edgeImage G f (edgeImage G g e) := by
  apply Subtype.ext
  simp only [edgeImage_val, Sym2.map_map]
  rfl

lemma edgeImage_one (e : G.edgeSet) : edgeImage G 1 e = e := by
  apply Subtype.ext
  simp only [edgeImage_val, OneMemClass.coe_one, Equiv.Perm.coe_one, Sym2.map_id', id_eq]

lemma act_mul (f g : GraphAut G) (a : Index G) : act G (f * g) a = act G f (act G g a) := by
  cases a with
  | inl v => rfl
  | inr e => simp only [act_inr, edgeImage_mul]

lemma act_one (a : Index G) : act G 1 a = a := by
  cases a with
  | inl v => rfl
  | inr e => simp only [act_inr, edgeImage_one]

lemma actK_mul (k : IndexKind) (f g : GraphAut G) (a : IdxType G k) :
    actK G k (f * g) a = actK G k f (actK G k g a) := by
  cases k
  · rfl
  · exact edgeImage_mul G f g a
  · exact act_mul G f g a

lemma actK_one (k : IndexKind) (a : IdxType G k) : actK G k 1 a = a := by
  cases k
  · rfl
  · exact edgeImage_one G a
  · exact act_one G a

lemma actK_inv_self (k : IndexKind) (h : GraphAut G) (a : IdxType G k) :
    actK G k h⁻¹ (actK G k h a) = a := by
  rw [← actK_mul, inv_mul_cancel, actK_one]

lemma toIndex_actK (k : IndexKind) (h : GraphAut G) (a : IdxType G k) :
    toIndex G k (actK G k h a) = act G h (toIndex G k a) := by
  cases k <;> rfl

/-! ### Conjugating a valid witness -/

lemma coe_conj_apply (h f : GraphAut G) (x : V) :
    (h * f * h⁻¹).val x = h.val (f.val (h.val.symm x)) := rfl

lemma validAt_conj {a : Index G} {f : GraphAut G} (hf : ValidAt G a f) (h : GraphAut G) :
    ValidAt G (act G h a) (h * f * h⁻¹) := by
  obtain ⟨hff, hne, hloc⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · calc h * f * h⁻¹ * (h * f * h⁻¹) = h * (f * f) * h⁻¹ := by group
      _ = 1 := by rw [hff]; group
  · intro hc
    apply hne
    calc f = h⁻¹ * (h * f * h⁻¹) * h := by group
      _ = 1 := by rw [hc]; group
  · cases a with
    | inl v =>
      obtain ⟨hfv, hmove⟩ := hloc
      refine ⟨?_, ?_⟩
      · rw [coe_conj_apply, Equiv.symm_apply_apply, hfv]
      · intro w hw hcw
        rw [coe_conj_apply] at hcw
        have hw' : G.Adj v (h.val.symm w) := by
          have := (h.property v (h.val.symm w)).mp
          rw [Equiv.apply_symm_apply] at this
          exact this hw
        apply hmove _ hw'
        have := congrArg h.val.symm hcw
        rwa [Equiv.symm_apply_apply] at this
    | inr e =>
      intro u' v' hs
      have hs' : s(h.val.symm u', h.val.symm v') = e.val := by
        have := congrArg (Sym2.map h.val.symm) hs
        rw [Sym2.map_mk] at this
        rw [this]
        change Sym2.map h.val.symm (Sym2.map h.val e.val) = e.val
        rw [Sym2.map_map]
        have hid : (h.val.symm ∘ h.val) = id := funext fun x => Equiv.symm_apply_apply _ x
        rw [hid, Sym2.map_id, id_eq]
      obtain ⟨h1, h2⟩ := hloc _ _ hs'
      refine ⟨?_, ?_⟩
      · rw [coe_conj_apply, h1, Equiv.apply_symm_apply]
      · rw [coe_conj_apply, h2, Equiv.apply_symm_apply]

/-! ### Part 1 (⇒): an equivariant witness is central in its stabilizer -/

lemma criterion_of_support {k : IndexKind} {H : Subgroup (Equiv.Perm V)}
    {σ : IdxType G k → GraphAut G} (hσ : IsSystem G k σ) (hS : Supports G k H σ) :
    CentralWitnessCriterion G k H := by
  intro a
  refine ⟨1, H.one_mem, σ a, hS.1 a, ?_, ?_⟩
  · rw [actK_one]; exact hσ.1 a
  · intro h hh hfix
    rw [actK_one] at hfix
    have heq := hS.2 h hh a
    rw [hfix] at heq
    calc σ a * h = h * σ a * h⁻¹ * h := by rw [← heq]
      _ = h * σ a := by group

/-! ### Part 1 (⇐): building a system from central witnesses -/

/-- Two elements of `H` carrying `r` to the same index conjugate a central witness at `r`
to the same element. -/
lemma conj_indep {k : IndexKind} {H : Subgroup (Equiv.Perm V)} {r : IdxType G k}
    {F : GraphAut G}
    (hcen : ∀ h : GraphAut G, h.val ∈ H → actK G k h r = r → F * h = h * F)
    {g g' : GraphAut G} (hg : g.val ∈ H) (hg' : g'.val ∈ H)
    (hgg : actK G k g r = actK G k g' r) : g * F * g⁻¹ = g' * F * g'⁻¹ := by
  have hsH : (g⁻¹ * g').val ∈ H := by
    simpa using H.mul_mem (H.inv_mem hg) hg'
  have hsfix : actK G k (g⁻¹ * g') r = r := by
    rw [actK_mul, ← hgg, actK_inv_self]
  have hs := hcen _ hsH hsfix
  calc g * F * g⁻¹ = g * (F * (g⁻¹ * g')) * g'⁻¹ := by group
    _ = g * ((g⁻¹ * g') * F) * g'⁻¹ := by rw [hs]
    _ = g' * F * g'⁻¹ := by group

/-- The orbit relation of `H` on indices of kind `k`. -/
def orbSetoid (k : IndexKind) (H : Subgroup (Equiv.Perm V)) : Setoid (IdxType G k) where
  r b b' := ∃ h : GraphAut G, h.val ∈ H ∧ actK G k h b = b'
  iseqv := by
    refine ⟨fun b => ⟨1, H.one_mem, actK_one G k b⟩, ?_, ?_⟩
    · rintro b b' ⟨h, hh, rfl⟩
      exact ⟨h⁻¹, by simpa using H.inv_mem hh, actK_inv_self G k h b⟩
    · rintro b b' b'' ⟨h, hh, rfl⟩ ⟨h', hh', rfl⟩
      exact ⟨h' * h, by simpa using H.mul_mem hh' hh, actK_mul G k h' h b⟩

lemma support_of_criterion {k : IndexKind} {H : Subgroup (Equiv.Perm V)}
    (hc : CentralWitnessCriterion G k H) :
    ∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ Supports G k H σ := by
  classical
  let S := orbSetoid G k H
  -- canonical representative of each orbit
  let R : IdxType G k → IdxType G k := fun b => (Quotient.mk S b).out
  have hR : ∀ b, S.r (R b) b := fun b => Quotient.mk_out (s := S) b
  have hRinv : ∀ h : GraphAut G, h.val ∈ H → ∀ b, R (actK G k h b) = R b := by
    intro h hh b
    show (Quotient.mk S _).out = (Quotient.mk S _).out
    rw [Quotient.sound (s := S) (show S.r (actK G k h b) b from
      ⟨h⁻¹, by simpa using H.inv_mem hh, actK_inv_self G k h b⟩)]
  -- data attached to a representative by the criterion
  let h₀ : IdxType G k → GraphAut G := fun a => Classical.choose (hc a)
  have hh₀ : ∀ a, (h₀ a).val ∈ H := fun a => (Classical.choose_spec (hc a)).1
  let F' : IdxType G k → GraphAut G := fun a => Classical.choose (Classical.choose_spec (hc a)).2
  have hF' := fun a => Classical.choose_spec (Classical.choose_spec (hc a)).2
  -- the base point of the orbit of `b` and its central witness
  let r : IdxType G k → IdxType G k := fun b => actK G k (h₀ (R b)) (R b)
  let F : IdxType G k → GraphAut G := fun b => F' (R b)
  have hrb : ∀ b, S.r (r b) b := fun b =>
    S.iseqv.trans (S.iseqv.symm ⟨h₀ (R b), hh₀ _, rfl⟩) (hR b)
  -- an element of `H` carrying the base point to `b`
  let g : IdxType G k → GraphAut G := fun b => Classical.choose (hrb b)
  have hg : ∀ b, (g b).val ∈ H := fun b => (Classical.choose_spec (hrb b)).1
  have hgb : ∀ b, actK G k (g b) (r b) = b := fun b => (Classical.choose_spec (hrb b)).2
  let σ : IdxType G k → GraphAut G := fun b => g b * F b * (g b)⁻¹
  have hσH : ∀ b, (σ b).val ∈ H := fun b => by
    have := H.mul_mem (H.mul_mem (hg b) (hF' (R b)).1) (H.inv_mem (hg b))
    show (g b * F b * (g b)⁻¹).val ∈ H
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    exact this
  have hequiv : ∀ h : GraphAut G, h.val ∈ H → ∀ b, σ (actK G k h b) = h * σ b * h⁻¹ := by
    intro h hh b
    have hRe := hRinv h hh b
    have hre : r (actK G k h b) = r b := by simp only [r, hRe]
    have hFe : F (actK G k h b) = F b := by simp only [F, hRe]
    have hcen := (hF' (R b)).2.2
    have key := conj_indep G (r := r b) (F := F b) hcen (g := g (actK G k h b)) (g' := h * g b)
      (hg _) (by simpa using H.mul_mem hh (hg b))
      (by rw [← hre, hgb, actK_mul, hre, hgb])
    simp only [σ, hFe, key]
    group
  refine ⟨σ, ⟨?_, ?_⟩, hσH, hequiv⟩
  · intro b
    have hv := validAt_conj G (hF' (R b)).2.1 (g b)
    rw [← toIndex_actK, hgb] at hv
    exact hv
  · intro a b
    rw [hequiv (σ a) (hσH a) b]
    group

/-! ### Part 2: the witness group supports the system -/

lemma loos_conj {k : IndexKind} {σ : IdxType G k → GraphAut G} (hσ : IsSystem G k σ)
    (c b : IdxType G k) : σ (actK G k (σ c) b) = σ c * σ b * (σ c)⁻¹ := by
  have h := hσ.2 c b
  calc σ (actK G k (σ c) b) = σ (actK G k (σ c) b) * σ c * (σ c)⁻¹ := by group
    _ = σ c * σ b * (σ c)⁻¹ := by rw [h]

lemma witnessGroup_supports {k : IndexKind} {σ : IdxType G k → GraphAut G}
    (hσ : IsSystem G k σ) : Supports G k (witnessGroup G k σ) σ := by
  refine ⟨fun a => Subgroup.subset_closure ⟨a, rfl⟩, ?_⟩
  have hle : witnessGroup G k σ ≤ GraphAut G :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨a, rfl⟩; exact (σ a).property)
  -- equivariance for every element of the closure
  suffices H : ∀ x ∈ witnessGroup G k σ, ∀ (hx : x ∈ GraphAut G) (a : IdxType G k),
      σ (actK G k ⟨x, hx⟩ a) = ⟨x, hx⟩ * σ a * (⟨x, hx⟩ : GraphAut G)⁻¹ by
    intro h hh a
    exact H h.val hh h.property a
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    intro hx a
    exact loos_conj G hσ c a
  | one =>
    intro hx a
    have h1 : (⟨1, hx⟩ : GraphAut G) = 1 := rfl
    rw [h1, actK_one]
    group
  | mul y z hy hz ihy ihz =>
    intro hx a
    have hyz : (⟨y * z, hx⟩ : GraphAut G) = ⟨y, hle hy⟩ * ⟨z, hle hz⟩ := rfl
    rw [hyz, actK_mul, ihy (hle hy), ihz (hle hz)]
    group
  | inv y hy ihy =>
    intro hx a
    have hyinv : (⟨y⁻¹, hx⟩ : GraphAut G) = (⟨y, hle hy⟩ : GraphAut G)⁻¹ := rfl
    rw [hyinv]
    set h : GraphAut G := ⟨y, hle hy⟩
    have := ihy (hle hy) (actK G k h⁻¹ a)
    rw [← actK_mul, mul_inv_cancel, actK_one] at this
    calc σ (actK G k h⁻¹ a) = h⁻¹ * (h * σ (actK G k h⁻¹ a) * h⁻¹) * h := by group
      _ = h⁻¹ * σ a * h⁻¹⁻¹ := by rw [← this]; group

/-! ### Part 3: supports of systems with edge witnesses are vertex-transitive -/

lemma transitive_of_steps (H : Subgroup (Equiv.Perm V))
    (hstep : ∀ x y : V, G.Adj x y → ∃ h ∈ H, h x = y) :
    ∀ {u v : V}, G.Walk u v → ∃ h ∈ H, h u = v
  | _, _, .nil => ⟨1, H.one_mem, rfl⟩
  | _, _, .cons hadj p => by
    obtain ⟨g, hg, hgx⟩ := hstep _ _ hadj
    obtain ⟨f, hf, hfx⟩ := transitive_of_steps H hstep p
    exact ⟨f * g, H.mul_mem hf hg, by simp [hgx, hfx]⟩

end RSGPaper.Thm32

open RSGPaper RSGPaper.Thm32 in
theorem solution {V : Type} [Finite V] (G : SimpleGraph V)
    (k : IndexKind) :
    (∀ H : Subgroup (Equiv.Perm V), H ≤ GraphAut G →
      ((∃ σ : IdxType G k → GraphAut G, IsSystem G k σ ∧ Supports G k H σ) ↔
        CentralWitnessCriterion G k H)) ∧
    (∀ σ : IdxType G k → GraphAut G, IsSystem G k σ → Supports G k (witnessGroup G k σ) σ) ∧
    (k ≠ IndexKind.vertex → G.Connected →
      ∀ (H : Subgroup (Equiv.Perm V)) (σ : IdxType G k → GraphAut G),
        IsSystem G k σ → Supports G k H σ → ∀ u v : V, ∃ h ∈ H, h u = v) := by
  refine ⟨fun H _ => ⟨fun ⟨σ, hσ, hS⟩ => criterion_of_support G hσ hS,
    support_of_criterion G⟩, fun σ hσ => witnessGroup_supports G hσ, ?_⟩
  intro hk hconn H σ hσ hS u v
  obtain ⟨p⟩ := hconn.preconnected u v
  refine transitive_of_steps G H ?_ p
  intro x y hxy
  let e : G.edgeSet := ⟨s(x, y), hxy⟩
  cases k with
  | vertex => exact absurd rfl hk
  | edge =>
    have hv : ValidAt G (.inr e) (σ e) := hσ.1 e
    exact ⟨(σ e).val, hS.1 e, (hv.2.2 x y rfl).1⟩
  | full =>
    have hv : ValidAt G (.inr e) (σ (.inr e)) := hσ.1 (.inr e)
    exact ⟨(σ (.inr e)).val, hS.1 (.inr e), (hv.2.2 x y rfl).1⟩
