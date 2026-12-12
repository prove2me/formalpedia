-- Prove2me | solution 1 for OptORAM.perfect_oram_960
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T08:22:17.692104+00:00
-- url     : https://prove2.me/submissions/873be626-38eb-49e6-86ae-ff5e5b4dbfc6

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Theorems.hex_22.hex_da.Thm_OptCompact_tight_compaction

-- ===== Solutions.PerfORAM.Count =====
section

/-! # PerfORAM.Count — uniform distributions: constant fibres, products, sigma decompositions -/

namespace PerfORAM

open scoped ENNReal

/-- Pushforward of a uniform distribution along a map with constant fibres over its image. -/
theorem map_uniform_const_fiber {X Y : Type*} [DecidableEq Y] (Sx : Finset X) (hx : Sx.Nonempty)
    (g : X → Y) (Sy : Finset Y) (hy : Sy.Nonempty) (c : ℕ)
    (himg : ∀ x ∈ Sx, g x ∈ Sy) (hfib : ∀ y ∈ Sy, (Sx.filter (fun x => g x = y)).card = c) :
    (PMF.uniformOfFinset Sx hx).map g = PMF.uniformOfFinset Sy hy := by
  classical
  have hcard : Sx.card = Sy.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise himg]
    rw [Finset.sum_congr rfl hfib]; simp [mul_comm]
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hcard; exact absurd (Finset.card_pos.mpr hx) (by omega)
    · exact h
  ext y
  rw [PMF.map_apply, PMF.uniformOfFinset_apply]
  rw [tsum_eq_sum (s := Sx) (by intro x hx'; simp [PMF.uniformOfFinset_apply, hx'])]
  rw [Finset.sum_congr rfl (g := fun x => if g x = y then (Sx.card : ℝ≥0∞)⁻¹ else 0) (by
    intro x hx'
    rw [PMF.uniformOfFinset_apply]
    by_cases h : g x = y
    · simp [h, hx']
    · simp [h, Ne.symm h])]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hyS : y ∈ Sy
  · rw [if_pos hyS, hfib y hyS, hcard]
    have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
    have hc'' : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
    rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast (Finset.card_pos.mpr hy).ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel hc' hc'', mul_one]
  · rw [if_neg hyS]
    have : Sx.filter (fun x => g x = y) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx' h; exact hyS (h ▸ himg x hx')
    rw [this]; simp

/-- Uniform on a product finset = independent uniforms. -/
theorem uniform_product {A B : Type*} (s : Finset A) (t : Finset B) (hs : s.Nonempty)
    (ht : t.Nonempty) :
    PMF.uniformOfFinset (s ×ˢ t) (hs.product ht) =
      (PMF.uniformOfFinset s hs).bind fun a => (PMF.uniformOfFinset t ht).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp only [PMF.uniformOfFinset_apply, Finset.mem_product, Finset.card_product, if_true]
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [ha, hb, ENNReal.mul_inv]
    · intro b' hb'; simp [Ne.symm hb']
  · intro a' ha'
    rw [PMF.map_apply]
    have : ∀ b', ((a, b) = (a', b')) = False := by
      intro b'; simp [Ne.symm ha']
    simp [this]

/-- Uniform on a sigma-type finset with fibres of equal size = uniform index, then uniform
element of its fibre. -/
theorem uniform_sigma {A B : Type*} [DecidableEq A] [DecidableEq B] (V : Finset A) (hV : V.Nonempty)
    (F : A → Finset B) (hF : ∀ v, (F v).Nonempty) (c : ℕ) (hc : ∀ v ∈ V, (F v).card = c)
    (hne : (V.biUnion fun v => (F v).image fun b => (v, b)).Nonempty) :
    PMF.uniformOfFinset (V.biUnion fun v => (F v).image fun b => (v, b)) hne =
      (PMF.uniformOfFinset V hV).bind fun v => (PMF.uniformOfFinset (F v) (hF v)).map fun b => (v, b) := by
  classical
  have hcard : (V.biUnion fun v => (F v).image fun b => (v, b)).card = V.card * c := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun v hv => by
        rw [Finset.card_image_of_injective _ (fun b b' h => by simpa using h), hc v hv]]
      simp
    · intro v _ v' _ hvv'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_image] at hx hx'
      obtain ⟨b, -, rfl⟩ := hx; obtain ⟨b', -, h⟩ := hx'
      exact hvv' (congrArg Prod.fst h).symm
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp only [PMF.uniformOfFinset_apply, if_true]
      have hmem : (a, b) ∈ V.biUnion (fun v => (F v).image fun b => (v, b)) ↔ a ∈ V ∧ b ∈ F a := by
        simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨v, hv, b', hb', rfl, rfl⟩; exact ⟨hv, hb'⟩
        · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩
      by_cases ha : a ∈ V
      · by_cases hb : b ∈ F a
        · rw [if_pos (hmem.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb, hcard, hc a ha, Nat.cast_mul,
            ENNReal.mul_inv (Or.inl (by exact_mod_cast (Finset.card_pos.mpr hV).ne'))
              (Or.inl (ENNReal.natCast_ne_top _))]
        · rw [if_neg (fun h => hb (hmem.mp h).2), if_neg hb, mul_zero]
      · rw [if_neg (fun h => ha (hmem.mp h).1), if_neg ha, zero_mul]
    · intro b' hb'; simp [Ne.symm hb']
  · intro a' ha'
    rw [PMF.map_apply]
    have : ∀ b', ((a, b) = (a', b')) = False := by
      intro b'; simp [Ne.symm ha']
    simp [this]

end PerfORAM

end


-- ===== Solutions.PerfORAM.PermCount =====
section

/-! # PerfORAM.PermCount — permutations extending a partial injection -/

namespace PerfORAM

open Equiv Finset

/-- Permutations of `Fin n` that agree with `f` on `D`. -/
def consPerm {n : ℕ} (D : Finset (Fin n)) (f : Fin n → Fin n) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ e ∈ D, σ e = f e

theorem exists_perm_extend {n : ℕ} (D : Finset (Fin n)) (f : Fin n → Fin n) (hf : Set.InjOn f D) :
    ∃ σ : Perm (Fin n), ∀ e ∈ D, σ e = f e := by
  classical
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (Finset.univ : Finset (Fin n)))
    (by simp) (Finset.subset_univ _) hf
  exact ⟨g.trans (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)), fun e he => by
    simp [hg e he]⟩

/-- Permutations fixing `D` pointwise. -/
theorem card_fixing {n : ℕ} (D : Finset (Fin n)) :
    (Finset.univ.filter fun τ : Perm (Fin n) => ∀ e ∈ D, τ e = e).card = (n - D.card).factorial := by
  classical
  have e1 : {τ : Perm (Fin n) // ∀ a, ¬ (a ∉ D) → τ a = a} ≃
      (Finset.univ.filter fun τ : Perm (Fin n) => ∀ e ∈ D, τ e = e) :=
    { toFun := fun τ => ⟨τ.1, by simpa using fun e he => τ.2 e (by simpa using he)⟩
      invFun := fun τ => ⟨τ.1, fun a ha => (Finset.mem_filter.mp τ.2).2 a (by simpa using ha)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, ← Fintype.card_congr e1,
    ← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun a : Fin n => a ∉ D)),
    Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- **Count.** Exactly `(n - |D|)!` permutations extend a partial injection defined on `D`. -/
theorem card_consPerm {n : ℕ} (D : Finset (Fin n)) (f : Fin n → Fin n) (hf : Set.InjOn f D) :
    (consPerm D f).card = (n - D.card).factorial := by
  classical
  obtain ⟨σ0, h0⟩ := exists_perm_extend D f hf
  rw [← card_fixing D]
  refine Finset.card_bij (fun σ _ => σ0.symm * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [consPerm, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro e he
    simp [Perm.mul_apply, hσ e he, ← h0 e he]
  · intro a _ b _ h; exact mul_left_cancel h
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨σ0 * τ, ?_, by ext x; simp [Perm.mul_apply]⟩
    simp only [consPerm, Finset.mem_filter, Finset.mem_univ, true_and]
    intro e he; simp [Perm.mul_apply, hτ e he, h0 e he]

theorem consPerm_nonempty {n : ℕ} (D : Finset (Fin n)) (f : Fin n → Fin n) (hf : Set.InjOn f D) :
    (consPerm D f).Nonempty := by
  rw [← Finset.card_pos, card_consPerm D f hf]; exact Nat.factorial_pos _

end PerfORAM

end


-- ===== Solutions.PerfORAM.Reveal =====
section

/-! # PerfORAM.Reveal — revealing slots of a product of uniform permutations

Hidden state: one permutation `σ k : Fin (n k) ≃ Fin (n k)` (element ↦ slot) per level `k`.
Revealed so far: a finite set `R` of triples `(k, e, p)` ("element `e` of level `k` sits in slot `p`").
Given `σ` uniform among the permutations consistent with `R`, revealing the slots of `r` fresh
elements gives a vector that is uniform on a set `Vpub` that depends on `R` only through the
revealed *slots*, and, conditioned on it, `σ` is uniform among those consistent with the
enlarged set. -/

namespace PerfORAM

open Equiv Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)

abbrev Hid := (k : ι) → Perm (Fin (n k))

/-- `σ` puts element `x.2.1` of level `x.1` in slot `x.2.2`. -/
def Sat (σ : Hid n) (x : ι × ℕ × ℕ) : Prop := ∃ h : x.2.1 < n x.1, (σ x.1 ⟨x.2.1, h⟩).val = x.2.2

noncomputable def consR (R : Finset (ι × ℕ × ℕ)) : Finset (Hid n) := by
  classical exact Finset.univ.filter fun σ => ∀ x ∈ R, Sat n σ x

/-- A consistent set of reveals: in range, and a partial injection on every level. -/
def ValidR (R : Finset (ι × ℕ × ℕ)) : Prop :=
  (∀ x ∈ R, x.2.1 < n x.1 ∧ x.2.2 < n x.1) ∧
    ∀ x ∈ R, ∀ y ∈ R, x.1 = y.1 → (x.2.1 = y.2.1 ↔ x.2.2 = y.2.2)

theorem sat_elem_eq {σ : Hid n} {k : ι} {e e' p : ℕ} (h1 : Sat n σ (k, e, p)) (h2 : Sat n σ (k, e', p)) :
    e = e' := by
  obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
  have : σ k ⟨e, h1⟩ = σ k ⟨e', h2⟩ := Fin.ext (h1'.trans h2'.symm)
  exact congrArg Fin.val ((σ k).injective this)

theorem sat_slot_eq {σ : Hid n} {k : ι} {e p p' : ℕ} (h1 : Sat n σ (k, e, p)) (h2 : Sat n σ (k, e, p')) :
    p = p' := by
  obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2
  exact h1'.symm.trans h2'

section card
variable {n}

/-- Elements of level `k` revealed in `R`. -/
noncomputable def domK (R : Finset (ι × ℕ × ℕ)) (k : ι) : Finset (Fin (n k)) := by
  classical exact Finset.univ.filter fun e => ∃ x ∈ R, x.1 = k ∧ x.2.1 = e.val

noncomputable def slotK (R : Finset (ι × ℕ × ℕ)) (k : ι) (e : Fin (n k)) : Fin (n k) := by
  classical exact
    if h : ∃ x ∈ R, x.1 = k ∧ x.2.1 = e.val then ⟨(Classical.choose h).2.2 % n k, Nat.mod_lt _ e.pos⟩
    else e

theorem slotK_val {R : Finset (ι × ℕ × ℕ)} (hR : ValidR n R) {x : ι × ℕ × ℕ} (hx : x ∈ R) {k : ι}
    (hk : x.1 = k) (e : Fin (n k)) (he : x.2.1 = e.val) : (slotK R k e).val = x.2.2 := by
  classical
  have hex : ∃ y ∈ R, y.1 = k ∧ y.2.1 = e.val := ⟨x, hx, hk, he⟩
  unfold slotK
  rw [dif_pos hex]
  obtain ⟨hy, hy1, hy2⟩ := Classical.choose_spec hex
  have := (hR.2 _ hy x hx (hy1.trans hk.symm)).mp (hy2.trans he.symm)
  simp only
  rw [this, Nat.mod_eq_of_lt (hk ▸ (hR.1 x hx).2)]

theorem mem_domK {R : Finset (ι × ℕ × ℕ)} {k : ι} {e : Fin (n k)} :
    e ∈ domK R k ↔ ∃ x ∈ R, x.1 = k ∧ x.2.1 = e.val := by
  classical simp [domK]

theorem mem_consR_iff {R : Finset (ι × ℕ × ℕ)} (hR : ValidR n R) (σ : Hid n) :
    σ ∈ consR n R ↔ ∀ k, σ k ∈ consPerm (domK R k) (slotK R k) := by
  classical
  simp only [consR, consPerm, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k e he
    obtain ⟨x, hx, hk, hxe⟩ := mem_domK.mp he
    subst hk
    obtain ⟨hlt, hσ⟩ := h x hx
    have he' : (⟨x.2.1, hlt⟩ : Fin (n x.1)) = e := Fin.ext hxe
    subst he'
    exact Fin.ext (hσ.trans (slotK_val hR hx rfl _ rfl).symm)
  · intro h x hx
    refine ⟨(hR.1 x hx).1, ?_⟩
    rw [h x.1 ⟨x.2.1, (hR.1 x hx).1⟩ (mem_domK.mpr ⟨x, hx, rfl, rfl⟩), slotK_val hR hx rfl _ rfl]

theorem injOn_slotK {R : Finset (ι × ℕ × ℕ)} (hR : ValidR n R) (k : ι) :
    Set.InjOn (slotK (n := n) R k) (↑(domK (n := n) R k) : Set (Fin (n k))) := by
  intro e he e' he' h
  obtain ⟨x, hx, hk, hxe⟩ := mem_domK.mp (Finset.mem_coe.mp he)
  obtain ⟨y, hy, hk', hye⟩ := mem_domK.mp (Finset.mem_coe.mp he')
  have h1 := slotK_val hR hx hk e hxe
  have h2 := slotK_val hR hy hk' e' hye
  rw [h] at h1
  exact Fin.ext (hxe.symm.trans (((hR.2 x hx y hy (hk.trans hk'.symm)).mpr (h1.symm.trans h2)).trans hye))

theorem card_domK {R : Finset (ι × ℕ × ℕ)} (hR : ValidR n R) (k : ι) :
    (domK (n := n) R k).card = (R.filter fun x => x.1 = k).card := by
  classical
  refine Finset.card_bij (fun e _ => (k, e.val, (slotK R k e).val)) ?_ ?_ ?_
  · intro e he
    obtain ⟨x, hx, hk, hxe⟩ := mem_domK.mp he
    rw [Finset.mem_filter]
    refine ⟨?_, rfl⟩
    rw [slotK_val hR hx hk e hxe]
    have : x = (k, e.val, x.2.2) := Prod.ext hk (Prod.ext hxe rfl)
    exact this ▸ hx
  · intro e _ e' _ h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext h.2.1
  · intro x hx
    obtain ⟨hx, hk⟩ := Finset.mem_filter.mp hx
    have hlt : x.2.1 < n k := hk ▸ (hR.1 x hx).1
    refine ⟨⟨x.2.1, hlt⟩, mem_domK.mpr ⟨x, hx, hk, rfl⟩, ?_⟩
    rw [slotK_val hR hx hk _ rfl]
    exact Prod.ext hk.symm rfl

/-- **Count.** `|consR R| = ∏ₖ (n k - |R ∩ level k|)!`. -/
theorem card_consR {R : Finset (ι × ℕ × ℕ)} (hR : ValidR n R) :
    (consR n R).card = ∏ k, (n k - (R.filter fun x => x.1 = k).card).factorial := by
  classical
  have : consR n R = Fintype.piFinset fun k => consPerm (domK R k) (slotK R k) := by
    ext σ; rw [mem_consR_iff hR, Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [card_consPerm _ _ (injOn_slotK hR k), card_domK hR k]

theorem consR_nonempty {R : Finset (ι × ℕ × ℕ)} (hR : ValidR n R) : (consR n R).Nonempty := by
  rw [← Finset.card_pos, card_consR hR]
  exact Finset.prod_pos fun k _ => Nat.factorial_pos _

end card

/-- Always nonempty version of `consR`. -/
noncomputable def consS (R : Finset (ι × ℕ × ℕ)) : Finset (Hid n) := by
  classical exact if (consR n R).Nonempty then consR n R else Finset.univ

theorem consS_nonempty (R : Finset (ι × ℕ × ℕ)) : (consS n R).Nonempty := by
  classical
  unfold consS; split_ifs with h
  · exact h
  · exact Finset.univ_nonempty

theorem consS_eq {R : Finset (ι × ℕ × ℕ)} (hR : ValidR n R) : consS n R = consR n R := by
  classical
  unfold consS; rw [if_pos (consR_nonempty hR)]

section reveal

variable {n} {r : ℕ} (kk : Fin r → ι) (ee : Fin r → ℕ) (he : ∀ i, ee i < n (kk i))

/-- The revealed slots. -/
def rev (σ : Hid n) : Fin r → ℕ := fun i => (σ (kk i) ⟨ee i, he i⟩).val

/-- Reveals after the new ones. -/
noncomputable def newR (R : Finset (ι × ℕ × ℕ)) (v : Fin r → ℕ) : Finset (ι × ℕ × ℕ) := by
  classical exact R ∪ Finset.univ.image fun i => (kk i, ee i, v i)

omit [Fintype ι] in
/-- Admissible reveal vectors: depends on `R` only through its (level, slot) pairs. -/
noncomputable def Vpub (n : ι → ℕ) (R : Finset (ι × ℕ × ℕ)) : Finset (Fin r → ℕ) := by
  classical exact (Fintype.piFinset fun i => Finset.range (n (kk i))).filter fun v =>
    (∀ i, ∀ x ∈ R, x.1 = kk i → x.2.2 ≠ v i) ∧ ∀ i j, kk i = kk j → v i = v j → i = j

variable {kk ee}

theorem mem_newR {R : Finset (ι × ℕ × ℕ)} {v : Fin r → ℕ} {x : ι × ℕ × ℕ} :
    x ∈ newR kk ee R v ↔ x ∈ R ∨ ∃ i, (kk i, ee i, v i) = x := by
  classical simp [newR]

include he in
theorem valid_newR {R : Finset (ι × ℕ × ℕ)} (hR : ValidR n R)
    (hfresh : ∀ i, ∀ x ∈ R, x.1 = kk i → x.2.1 ≠ ee i)
    (hdist : ∀ i j, kk i = kk j → ee i = ee j → i = j) {v : Fin r → ℕ} (hv : v ∈ Vpub kk n R) :
    ValidR n (newR kk ee R v) := by
  classical
  simp only [Vpub, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hv
  obtain ⟨hvr, hvs, hvd⟩ := hv
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · rcases mem_newR.mp hx with hx | ⟨i, rfl⟩
    · exact hR.1 x hx
    · exact ⟨he i, hvr i⟩
  · rcases mem_newR.mp hx with hx | ⟨i, rfl⟩ <;> rcases mem_newR.mp hy with hy | ⟨j, rfl⟩
    · exact hR.2 x hx y hy hxy
    · exact ⟨fun h => absurd h (hfresh j x hx hxy), fun h => absurd h (hvs j x hx hxy)⟩
    · exact ⟨fun h => absurd h.symm (hfresh i y hy hxy.symm), fun h => absurd h.symm (hvs i y hy hxy.symm)⟩
    · simp only at hxy ⊢
      constructor
      · intro h; rw [hdist i j hxy h]
      · intro h; rw [hvd i j hxy h]

theorem rev_mem_Vpub {R : Finset (ι × ℕ × ℕ)} (hfresh : ∀ i, ∀ x ∈ R, x.1 = kk i → x.2.1 ≠ ee i)
    (hdist : ∀ i j, kk i = kk j → ee i = ee j → i = j) {σ : Hid n} (hσ : σ ∈ consR n R) :
    rev kk ee he σ ∈ Vpub kk n R := by
  classical
  simp only [consR, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  simp only [Vpub, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, rev]
  refine ⟨fun i => (σ _ _).isLt, fun i x hx hk h => ?_, fun i j hk h => ?_⟩
  · have hs' : Sat n σ (kk i, ee i, (σ (kk i) ⟨ee i, he i⟩).val) := ⟨he i, rfl⟩
    generalize (σ (kk i) ⟨ee i, he i⟩).val = pi at hs' h
    obtain ⟨k0, e0, p0⟩ := x
    simp only at hk h ⊢
    subst hk h
    exact hfresh i _ hx rfl (sat_elem_eq n (hσ _ hx) hs')
  · have h1 : Sat n σ (kk i, ee i, (σ (kk i) ⟨ee i, he i⟩).val) := ⟨he i, rfl⟩
    have h2 : Sat n σ (kk j, ee j, (σ (kk j) ⟨ee j, he j⟩).val) := ⟨he j, rfl⟩
    generalize (σ (kk i) ⟨ee i, he i⟩).val = pi at h1 h
    generalize (σ (kk j) ⟨ee j, he j⟩).val = pj at h2 h
    subst h
    rw [← hk] at h2
    exact hdist i j hk (sat_elem_eq n h1 h2)

theorem mem_consR_newR {R : Finset (ι × ℕ × ℕ)} {σ : Hid n} {v : Fin r → ℕ} :
    σ ∈ consR n (newR kk ee R v) ↔ σ ∈ consR n R ∧ rev kk ee he σ = v := by
  classical
  simp only [consR, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun x hx => h x (mem_newR.mpr (Or.inl hx)), funext fun i => ?_⟩
    obtain ⟨_, hs⟩ := h _ (mem_newR.mpr (Or.inr ⟨i, rfl⟩))
    exact hs
  · rintro ⟨h, rfl⟩ x hx
    rcases mem_newR.mp hx with hx | ⟨i, rfl⟩
    · exact h x hx
    · exact ⟨he i, rfl⟩

theorem card_newR_level {R : Finset (ι × ℕ × ℕ)} (hfresh : ∀ i, ∀ x ∈ R, x.1 = kk i → x.2.1 ≠ ee i)
    (hdist : ∀ i j, kk i = kk j → ee i = ee j → i = j) (v : Fin r → ℕ) (k : ι) :
    ((newR kk ee R v).filter fun x => x.1 = k).card =
      (R.filter fun x => x.1 = k).card + (Finset.univ.filter fun i => kk i = k).card := by
  classical
  unfold newR
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  · congr 1
    rw [Finset.filter_image, Finset.card_image_of_injective _ (by
      intro i j h; simp only [Prod.mk.injEq] at h; exact hdist i j h.1 h.2.1)]
    try rfl
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨⟨i, rfl⟩, -⟩ := hx'
    exact hfresh i _ hx.1 rfl rfl

/-- **Revealing fresh slots.** For `σ` uniform among the permutations consistent with `R`, the
revealed vector is uniform on `Vpub` and, given it, `σ` is uniform among the permutations
consistent with the enlarged reveal set. -/
theorem reveal_uniform {R : Finset (ι × ℕ × ℕ)} (hR : ValidR n R)
    (hfresh : ∀ i, ∀ x ∈ R, x.1 = kk i → x.2.1 ≠ ee i)
    (hdist : ∀ i j, kk i = kk j → ee i = ee j → i = j)
    (hV : (Vpub kk n R).Nonempty) :
    (PMF.uniformOfFinset (consR n R) (consR_nonempty hR)).map (fun σ => (rev kk ee he σ, σ)) =
      (PMF.uniformOfFinset (Vpub kk n R) hV).bind fun v =>
        (PMF.uniformOfFinset (consS n (newR kk ee R v)) (consS_nonempty n _)).map fun σ => (v, σ) := by
  classical
  have hval := fun v (hv : v ∈ Vpub kk n R) => valid_newR he hR hfresh hdist hv
  set Sy := (Vpub kk n R).biUnion fun v => (consS n (newR kk ee R v)).image fun σ => (v, σ) with hSy
  have hmemSy : ∀ v σ, (v, σ) ∈ Sy ↔ v ∈ Vpub kk n R ∧ σ ∈ consR n (newR kk ee R v) := by
    intro v σ
    rw [hSy, Finset.mem_biUnion]
    constructor
    · rintro ⟨v', hv', hm⟩
      obtain ⟨σ', hσ', he'⟩ := Finset.mem_image.mp hm
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      exact ⟨hv', by rwa [consS_eq n (hval v' hv')] at hσ'⟩
    · rintro ⟨hv, hσ⟩
      exact ⟨v, hv, Finset.mem_image.mpr ⟨σ, by rwa [consS_eq n (hval v hv)], rfl⟩⟩
  obtain ⟨σ0, hσ0⟩ := consR_nonempty hR
  have hne : Sy.Nonempty := ⟨(rev kk ee he σ0, σ0), (hmemSy _ _).mpr
    ⟨rev_mem_Vpub he hfresh hdist hσ0, (mem_consR_newR he).mpr ⟨hσ0, rfl⟩⟩⟩
  refine (map_uniform_const_fiber _ _ _ Sy hne 1 ?_ ?_).trans ?_
  · intro σ hσ
    exact (hmemSy _ _).mpr ⟨rev_mem_Vpub he hfresh hdist hσ, (mem_consR_newR he).mpr ⟨hσ, rfl⟩⟩
  · rintro ⟨v, σ⟩ hy
    obtain ⟨hv, hσ⟩ := (hmemSy _ _).mp hy
    obtain ⟨hσR, hrev⟩ := (mem_consR_newR he).mp hσ
    rw [Finset.card_eq_one]
    refine ⟨σ, Finset.ext fun σ' => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, -, h⟩; exact h
    · rintro rfl; exact ⟨hσR, hrev, rfl⟩
  · apply uniform_sigma _ hV _ (fun v => consS_nonempty n _)
      (∏ k, (n k - ((R.filter fun x => x.1 = k).card +
        (Finset.univ.filter fun i => kk i = k).card)).factorial)
    intro v hv
    rw [consS_eq n (hval v hv), card_consR (hval v hv)]
    exact Finset.prod_congr rfl fun k _ => by rw [card_newR_level hfresh hdist]

end reveal

end PerfORAM

end


-- ===== Solutions.PerfORAM.Abs =====
section

set_option autoImplicit false

/-! # PerfORAM.Abs — U1: the abstract scheme of design U

Parameters: `D` (tree height = blocks fetched per access), `K` (number of levels),
level `k ∈ [1, K]` has `nn k = D·2^k` slots. Heap ids: root `1`, non-root blocks `[2, 2^(D+1))`,
the depth-`d` block on the path of address `a` is `pid a d = (2^D + a/64) / 2^d`.

Abstract state: counter `t < 2^(K-1)`, top flag, logical data, `loc b` (level of the live copy of
block `b`, `0` = never written), `ids k` (blocks built into level `k` this epoch, element `e` of a
level is `(ids k)[e]` for `e < |ids k|`, otherwise dummy number `e - |ids k|`), reveal set `R`
(element `e` of level `k` was found in slot `p`).

Level `k < K` is full iff `2^(k-1) ≤ t mod 2^k`, level `K` iff `top`. After access `t+1`,
level `j = jOf t` (`ν₂(t+1)+1`, or `K` when `t+1 = 2^(K-1)`) is rebuilt from all newer levels. -/

namespace PerfORAM.Abs

open OblivRAM

section defs
variable (D K : ℕ)

/-- Slots of level `k`. -/
def nn (k : Fin (K + 1)) : ℕ := D * 2 ^ (k : ℕ)

/-- Level `k` is full. -/
def fullB (t : ℕ) (top : Bool) (k : ℕ) : Bool :=
  decide (1 ≤ k) && (if k < K then decide (2 ^ (k - 1) ≤ t % 2 ^ k) else (decide (k = K) && top))

/-- Accesses since level `k` was built. -/
def age (t k : ℕ) : ℕ := if k < K then t % 2 ^ (k - 1) else t

/-- Full levels, increasing. -/
def FL (t : ℕ) (top : Bool) : List ℕ := (List.range' 1 K).filter (fullB K t top)

/-- Level rebuilt after the access with counter `t`. -/
def jOf (t : ℕ) : ℕ := if t + 1 = 2 ^ (K - 1) then K else padicValNat 2 (t + 1) + 1

def leaf (a : ℕ) : ℕ := 2 ^ D + a / 64
def pid (a d : ℕ) : ℕ := leaf D a / 2 ^ d
def onPathB (a b : ℕ) : Bool := (List.range D).any fun d => pid D a d == b

/-- Non-root block ids. -/
def blk : Finset ℕ := Finset.Ico 2 (2 ^ (D + 1))
end defs

structure St (w N D K : ℕ) where
  t : ℕ
  top : Bool
  dat : Fin N → Word w
  loc : ℕ → ℕ
  ids : ℕ → List ℕ
  R : Finset (Fin (K + 1) × ℕ × ℕ)

variable {w N D K : ℕ}

def full (s : St w N D K) (k : ℕ) : Prop := fullB K s.t s.top k = true

/-! ### Probes of one access -/

def nL (s : St w N D K) : ℕ := (FL K s.t s.top).length
def r (s : St w N D K) : ℕ := D * nL s

/-- Depth index `j` (depth `D-1-j`) and level of probe `i`. -/
def jd (s : St w N D K) (i : ℕ) : ℕ := i / nL s
def kN (s : St w N D K) (i : ℕ) : ℕ := (FL K s.t s.top).getD (i % nL s) 0

def kk (s : St w N D K) (i : Fin (r s)) : Fin (K + 1) := ⟨kN s i % (K + 1), Nat.mod_lt _ (by omega)⟩

/-- Element probed by probe `i` for address `a`. -/
def eeN (s : St w N D K) (a i : ℕ) : ℕ :=
  if s.loc (pid D a (D - 1 - jd s i)) = kN s i then (s.ids (kN s i)).idxOf (pid D a (D - 1 - jd s i))
  else (s.ids (kN s i)).length + D * age K s.t (kN s i) + jd s i

def ee (s : St w N D K) (a : ℕ) (i : Fin (r s)) : ℕ := eeN s a i

/-! ### Abstract step -/

def jS (s : St w N D K) : ℕ := jOf K s.t

def locN (s : St w N D K) (a : ℕ) (b : ℕ) : ℕ :=
  if onPathB D a b = true ∨ (s.loc b ≠ 0 ∧ (s.loc b < jS s ∨ jS s = K)) then jS s else s.loc b

def idsN (s : St w N D K) (a : ℕ) (k : ℕ) : List ℕ :=
  if k = jS s then ((blk D).filter fun b => locN s a b = jS s).sort (· ≤ ·)
  else if k < jS s ∨ jS s = K then [] else s.ids k

/-- The abstract step, given the enlarged reveal set `R1` (= `newR kk ee R v`). -/
def stepR (s : St w N D K) (q : Req w N) (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) : St w N D K where
  t := if s.t + 1 = 2 ^ (K - 1) then 0 else s.t + 1
  top := s.top || decide (s.t + 1 = 2 ^ (K - 1))
  dat := if q.isWrite then Function.update s.dat q.addr q.data else s.dat
  loc := locN s q.addr
  ids := idsN s q.addr
  R := R1.filter fun x => jS s < x.1.val

/-! ### Invariant -/

structure Inv (s : St w N D K) : Prop where
  ht : s.t < 2 ^ (K - 1)
  hloc : ∀ b, s.loc b ≠ 0 → b ∈ blk D ∧ s.loc b ≤ K ∧ full s (s.loc b)
  hclos : ∀ b, s.loc b ≠ 0 → 4 ≤ b → s.loc (b / 2) ≠ 0 ∧ s.loc (b / 2) ≤ s.loc b
  hnodup : ∀ k, (s.ids k).Nodup
  hempty : ∀ k, ¬ full s k → s.ids k = []
  hids : ∀ k, ∀ b ∈ s.ids k, s.loc b ≠ 0 ∧ s.loc b ≤ k
  hmem : ∀ b, s.loc b ≠ 0 → b ∈ s.ids (s.loc b)
  hcnt : ∀ k, 1 ≤ k → k < K → ((blk D).filter fun b => s.loc b ≠ 0 ∧ s.loc b ≤ k).card ≤ D * (s.t % 2 ^ k)
  hlen : ∀ k, full s k → (s.ids k).length ≤ D * 2 ^ (k - 1)
  hR : ValidR (nn D K) s.R
  hRel : ∀ x ∈ s.R, full s x.1 ∧
    ((∃ h : x.2.1 < (s.ids x.1).length, s.loc ((s.ids x.1)[x.2.1]) ≠ x.1) ∨
      ((s.ids x.1).length ≤ x.2.1 ∧ x.2.1 < (s.ids x.1).length + D * age K s.t x.1))

/-! ### Schedule arithmetic -/

theorem jOf_facts (t : ℕ) (ht : t < 2 ^ (K - 1)) (hne : t + 1 ≠ 2 ^ (K - 1)) :
    1 ≤ jOf K t ∧ jOf K t < K ∧ 2 ^ (jOf K t - 1) ∣ t + 1 ∧ ¬ 2 ^ jOf K t ∣ t + 1 := by
  have hj : jOf K t = padicValNat 2 (t + 1) + 1 := by unfold jOf; rw [if_neg hne]
  rw [hj]
  have h1 : 2 ^ padicValNat 2 (t + 1) ∣ t + 1 := pow_padicValNat_dvd
  have h2 : ¬ 2 ^ (padicValNat 2 (t + 1) + 1) ∣ t + 1 := pow_succ_padicValNat_not_dvd (by omega)
  have h3 : 2 ^ padicValNat 2 (t + 1) ≤ t + 1 := Nat.le_of_dvd (by omega) h1
  have h4 : padicValNat 2 (t + 1) < K - 1 := by
    by_contra hc
    have : 2 ^ (K - 1) ≤ 2 ^ padicValNat 2 (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨by omega, by omega, by simpa using h1, h2⟩

theorem jOf_top (t : ℕ) (he : t + 1 = 2 ^ (K - 1)) : jOf K t = K := by unfold jOf; rw [if_pos he]

/-- `t+1 mod 2^k` for `k ≥ j`. -/
theorem mod_succ (t k : ℕ) (h : ¬ 2 ^ k ∣ t + 1) : (t + 1) % 2 ^ k = t % 2 ^ k + 1 := by
  have hp : 0 < 2 ^ k := by positivity
  have h1 : t % 2 ^ k < 2 ^ k := Nat.mod_lt _ hp
  rw [Nat.add_mod]
  by_cases hk : k = 0
  · subst hk; simp at h
  have h1' : 1 % 2 ^ k = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow hk)
  rw [h1']
  rcases Nat.lt_or_ge (t % 2 ^ k + 1) (2 ^ k) with h2 | h2
  · exact Nat.mod_eq_of_lt h2
  · exfalso; apply h
    have : t % 2 ^ k + 1 = 2 ^ k := by omega
    have e := Nat.div_add_mod t (2 ^ k)
    exact ⟨t / 2 ^ k + 1, by rw [mul_add, mul_one]; omega⟩

theorem full_iff_lt (s : St w N D K) (k : ℕ) (hk : k < K) :
    full s k ↔ 1 ≤ k ∧ 2 ^ (k - 1) ≤ s.t % 2 ^ k := by
  simp [full, fullB, hk]

theorem full_K (s : St w N D K) (hK : 1 ≤ K) : full s K ↔ s.top = true := by
  simp [full, fullB, hK]

theorem full_le (s : St w N D K) (k : ℕ) (h : full s k) : 1 ≤ k ∧ k ≤ K := by
  simp only [full, fullB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  by_contra hc
  rw [if_neg (by omega)] at h
  simp at h; omega

theorem mod_zero_of_le (t j k : ℕ) (hd : 2 ^ (j - 1) ∣ t + 1) (hk : k ≤ j - 1) : (t + 1) % 2 ^ k = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) hd)

theorem mod_at_j (t j : ℕ) (hj : 1 ≤ j) (hd : 2 ^ (j - 1) ∣ t + 1) (hnd : ¬ 2 ^ j ∣ t + 1) :
    (t + 1) % 2 ^ j = 2 ^ (j - 1) := by
  have hpj : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
  have h1 : 2 ^ (j - 1) ∣ (t + 1) % 2 ^ j := (Nat.dvd_mod_iff ⟨2, by rw [hpj]; ring⟩).mpr hd
  obtain ⟨c, hc⟩ := h1
  have hlt : (t + 1) % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
  have hne : (t + 1) % 2 ^ j ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hp : 0 < 2 ^ (j - 1) := by positivity
  rw [hc] at hlt hne ⊢
  rw [hpj] at hlt
  have : c < 2 := by
    by_contra h; push Not at h
    have := Nat.mul_le_mul_left (2 ^ (j - 1)) h; linarith
  interval_cases c
  · simp at hne
  · ring

/-- Fullness after a non-top access. -/
theorem fullB_succ (t : ℕ) (top : Bool) (j : ℕ) (hj : 1 ≤ j) (hjK : j < K)
    (hd : 2 ^ (j - 1) ∣ t + 1) (hnd : ¬ 2 ^ j ∣ t + 1) (k : ℕ) :
    fullB K (t + 1) top k = true ↔ k = j ∨ (j < k ∧ fullB K t top k = true) := by
  simp only [fullB, Bool.and_eq_true, decide_eq_true_eq]
  rcases Nat.lt_or_ge k K with hkK | hkK
  · simp only [if_pos hkK, decide_eq_true_eq]
    rcases Nat.lt_trichotomy k j with hkj | rfl | hkj
    · have : (t + 1) % 2 ^ k = 0 := mod_zero_of_le t j k hd (by omega)
      rw [this]
      constructor
      · rintro ⟨_, h⟩; have : 0 < 2 ^ (k - 1) := by positivity
        omega
      · rintro (h | ⟨h, _⟩) <;> omega
    · rw [mod_at_j t k hj hd hnd]; simp [hj]
    · have hnk : ¬ 2 ^ k ∣ t + 1 := fun h => hnd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hkj.le) h)
      rw [mod_succ t k hnk]
      have hnk1 : ¬ 2 ^ (k - 1) ∣ t + 1 := fun h => hnd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h)
      have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      constructor
      · rintro ⟨h1, h2⟩
        refine Or.inr ⟨hkj, h1, ?_⟩
        by_contra hc; push Not at hc
        apply hnk1
        have e := Nat.div_add_mod t (2 ^ k)
        have : t % 2 ^ k + 1 = 2 ^ (k - 1) := by omega
        have e' : 2 * 2 ^ (k - 1) * (t / 2 ^ k) + t % 2 ^ k = t := by rw [← hk2]; exact e
        exact ⟨2 * (t / 2 ^ k) + 1, by linarith⟩
      · rintro (h | ⟨_, h1, h2⟩)
        · omega
        · exact ⟨h1, by omega⟩
  · have h1 : ¬ k < K := by omega
    simp only [if_neg h1]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, h1, h2⟩
    · rintro (h | ⟨_, h⟩)
      · omega
      · exact h

theorem age_succ (t j k : ℕ) (hj : 1 ≤ j) (hnd : ¬ 2 ^ j ∣ t + 1) (hk : j < k) :
    age K (t + 1) k = age K t k + 1 := by
  unfold age
  split_ifs
  · exact mod_succ t (k - 1) fun h => hnd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h)
  · rfl

theorem not_full_j (t : ℕ) (top : Bool) (j : ℕ) (hj : 1 ≤ j) (hjK : j < K)
    (hd : 2 ^ (j - 1) ∣ t + 1) (hnd : ¬ 2 ^ j ∣ t + 1) : fullB K t top j = false := by
  have h := mod_at_j t j hj hd hnd
  rw [mod_succ t j hnd] at h
  simp only [fullB, if_pos hjK]
  simp; omega

/-! ### Paths -/

theorem pid_bounds (a d : ℕ) (ha : a / 64 < 2 ^ D) (hd : d ≤ D) :
    2 ^ (D - d) ≤ pid D a d ∧ pid D a d < 2 ^ (D - d + 1) := by
  unfold pid leaf
  have e : 2 ^ D = 2 ^ (D - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
  have hp : 0 < 2 ^ d := by positivity
  constructor
  · rw [Nat.le_div_iff_mul_le hp, ← e]; omega
  · rw [Nat.div_lt_iff_lt_mul hp, pow_succ, mul_comm (2 ^ (D - d)) 2, mul_assoc, ← e]; omega

theorem pid_succ (a d : ℕ) : pid D a (d + 1) = pid D a d / 2 := by
  unfold pid; rw [Nat.div_div_eq_div_mul, pow_succ]

theorem pid_mem_blk (a d : ℕ) (ha : a / 64 < 2 ^ D) (hd : d < D) : pid D a d ∈ blk D := by
  have h := pid_bounds a d ha hd.le
  have h2 : 2 ≤ 2 ^ (D - d) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (D - d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (D - d + 1) ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [blk, Finset.mem_Ico]; omega

theorem pid_inj (a d d' : ℕ) (ha : a / 64 < 2 ^ D) (hd : d ≤ D) (hd' : d' ≤ D)
    (h : pid D a d = pid D a d') : d = d' := by
  have h1 := pid_bounds a d ha hd
  have h2 := pid_bounds a d' ha hd'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : 2 ^ (D - d' + 1) ≤ 2 ^ (D - d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : 2 ^ (D - d + 1) ≤ 2 ^ (D - d') := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem onPathB_iff (a b : ℕ) : onPathB D a b = true ↔ ∃ d < D, pid D a d = b := by
  simp [onPathB]

theorem card_path (a : ℕ) : ((blk D).filter fun b => onPathB D a b = true).card ≤ D := by
  calc ((blk D).filter fun b => onPathB D a b = true).card ≤ ((Finset.range D).image (pid D a)).card := by
        apply Finset.card_le_card
        intro b hb
        simp only [Finset.mem_filter, onPathB_iff] at hb
        obtain ⟨_, d, hd, rfl⟩ := hb
        exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, rfl⟩
    _ ≤ (Finset.range D).card := Finset.card_image_le
    _ = D := Finset.card_range D

/-- The parent of a path block of depth `< D-1` is on the path. -/
theorem onPath_parent (a b : ℕ) (ha : a / 64 < 2 ^ D) (hb : onPathB D a b = true) (h4 : 4 ≤ b) :
    onPathB D a (b / 2) = true := by
  rw [onPathB_iff] at hb ⊢
  obtain ⟨d, hd, rfl⟩ := hb
  refine ⟨d + 1, ?_, (pid_succ a d)⟩
  by_contra hc
  have hD : d + 1 = D := by omega
  have := pid_bounds a (d + 1) ha (by omega)
  rw [pid_succ] at this
  rw [hD, Nat.sub_self, pow_zero, zero_add] at this
  omega

/-! ### Probes -/

theorem mem_FL (t : ℕ) (top : Bool) (k : ℕ) : k ∈ FL K t top ↔ 1 ≤ k ∧ k ≤ K ∧ fullB K t top k = true := by
  simp only [FL, List.mem_filter, List.mem_range'_1]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩

theorem nodup_FL (t : ℕ) (top : Bool) : (FL K t top).Nodup := (List.nodup_range' ..).filter _

section probe
variable (s : St w N D K)

theorem getD_FL (i : Fin (r s)) (h : (i : ℕ) % nL s < nL s) :
    (FL K s.t s.top).getD (i % nL s) 0 = (FL K s.t s.top)[(i : ℕ) % nL s]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem nL_pos (i : Fin (r s)) : 0 < nL s := by
  have := i.2; unfold r at this
  rcases Nat.eq_zero_or_pos (nL s) with h | h
  · have h0 : D * nL s = 0 := by rw [h, mul_zero]
    omega
  · exact h

theorem jd_lt (i : Fin (r s)) : jd s i < D := by
  have := i.2; unfold r at this; unfold jd
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)

theorem kN_mem (i : Fin (r s)) : kN s i ∈ FL K s.t s.top := by
  unfold kN
  rw [getD_FL s i (Nat.mod_lt _ (nL_pos s i))]
  exact List.getElem_mem _

theorem kN_full (i : Fin (r s)) : full s (kN s i) := ((mem_FL _ _ _).mp (kN_mem s i)).2.2

theorem kN_le (i : Fin (r s)) : 1 ≤ kN s i ∧ kN s i ≤ K := by
  have := (mem_FL _ _ _).mp (kN_mem s i); exact ⟨this.1, this.2.1⟩

theorem kk_val (i : Fin (r s)) : (kk s i).val = kN s i := Nat.mod_eq_of_lt (by have := kN_le s i; omega)

theorem i_decomp (i : Fin (r s)) : (i : ℕ) = jd s i * nL s + (i : ℕ) % nL s := by
  unfold jd; rw [mul_comm]; exact (Nat.div_add_mod _ _).symm

end probe

theorem age_lt (s : St w N D K) (hs : Inv s) (k : ℕ) (hk : 1 ≤ k) (hkK : k ≤ K) :
    age K s.t k < 2 ^ (k - 1) := by
  unfold age
  split_ifs with h
  · exact Nat.mod_lt _ (by positivity)
  · have : k = K := by omega
    subst this; exact hs.ht

theorem idx_lt (s : St w N D K) (hs : Inv s) (b : ℕ) (hb : s.loc b ≠ 0) :
    (s.ids (s.loc b)).idxOf b < (s.ids (s.loc b)).length :=
  List.idxOf_lt_length_iff.mpr (hs.hmem b hb)

theorem ee_lt (s : St w N D K) (hs : Inv s) (a : ℕ) (i : Fin (r s)) : ee s a i < nn D K (kk s i) := by
  unfold ee eeN nn
  rw [kk_val]
  have hf := kN_full s i
  have hl := hs.hlen _ hf
  have hk := kN_le s i
  have h2 : 2 ^ kN s i = 2 * 2 ^ (kN s i - 1) := by rw [← pow_succ']; congr 1; omega
  split_ifs with h
  · have hb : s.loc (pid D a (D - 1 - jd s i)) ≠ 0 := by rw [h]; omega
    have := idx_lt s hs _ hb
    rw [h] at this
    rw [h2]; nlinarith
  · have ha := age_lt s hs _ hk.1 hk.2
    have hj := jd_lt s i
    have : D * age K s.t (kN s i) + D ≤ D * 2 ^ (kN s i - 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ha
    rw [h2]; nlinarith

theorem hfresh (s : St w N D K) (hs : Inv s) (a : ℕ) (i : Fin (r s)) :
    ∀ x ∈ s.R, x.1 = kk s i → x.2.1 ≠ ee s a i := by
  intro x hx hxk hxe
  have hk : (x.1 : ℕ) = kN s i := by rw [hxk, kk_val]
  obtain ⟨_, hrel⟩ := hs.hRel x hx
  rw [hk] at hrel
  unfold ee eeN at hxe
  split_ifs at hxe with h
  · have hb : s.loc (pid D a (D - 1 - jd s i)) ≠ 0 := by rw [h]; have := kN_le s i; omega
    have hlt := idx_lt s hs _ hb
    rw [h] at hlt
    rcases hrel with ⟨hlt', hne⟩ | ⟨h1, _⟩
    · apply hne
      simp only [hxe, List.getElem_idxOf]; rw [h]
    · omega
  · rcases hrel with ⟨hlt', _⟩ | ⟨_, h2⟩ <;> omega

theorem hdist (s : St w N D K) (hs : Inv s) (a : ℕ) (ha : a / 64 < 2 ^ D) (i i' : Fin (r s)) :
    kk s i = kk s i' → ee s a i = ee s a i' → i = i' := by
  intro hk he
  have hk' : kN s i = kN s i' := by rw [← kk_val, ← kk_val, hk]
  have hm : (i : ℕ) % nL s = (i' : ℕ) % nL s := by
    unfold kN at hk'
    rw [getD_FL s i (Nat.mod_lt _ (nL_pos s i)), getD_FL s i' (Nat.mod_lt _ (nL_pos s i'))] at hk'
    exact (List.Nodup.getElem_inj_iff (nodup_FL _ _)).mp hk'
  suffices hj : jd s i = jd s i' by
    apply Fin.ext; rw [i_decomp s i, i_decomp s i', hj, hm]
  have hji := jd_lt s i
  have hji' := jd_lt s i'
  unfold ee eeN at he
  rw [← hk'] at he
  have hkpos := (kN_le s i).1
  split_ifs at he with h1 h2 h2
  · have hb1 : s.loc (pid D a (D - 1 - jd s i)) ≠ 0 := by omega
    have hb2 : s.loc (pid D a (D - 1 - jd s i')) ≠ 0 := by omega
    have m1 := hs.hmem _ hb1; rw [h1] at m1
    have m2 := hs.hmem _ hb2; rw [h2] at m2
    have e1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr m1)
    have e2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr m2)
    have : pid D a (D - 1 - jd s i) = pid D a (D - 1 - jd s i') := by
      rw [← e1, ← e2]; simp only [he]
    have := pid_inj a _ _ ha (by omega) (by omega) this
    omega
  · have hb1 : s.loc (pid D a (D - 1 - jd s i)) ≠ 0 := by omega
    have m1 := hs.hmem _ hb1; rw [h1] at m1
    have := List.idxOf_lt_length_iff.mpr m1
    omega
  · have hb2 : s.loc (pid D a (D - 1 - jd s i')) ≠ 0 := by omega
    have m2 := hs.hmem _ hb2; rw [h2] at m2
    have := List.idxOf_lt_length_iff.mpr m2
    omega
  · omega

/-! ### Preservation of the invariant -/

theorem validR_filter {R : Finset (Fin (K + 1) × ℕ × ℕ)} (h : ValidR (nn D K) R) (P : Fin (K + 1) × ℕ × ℕ → Prop)
    [DecidablePred P] : ValidR (nn D K) (R.filter P) :=
  ⟨fun x hx => h.1 x (Finset.mem_filter.mp hx).1,
    fun x hx y hy => h.2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1⟩

theorem locN_def (s : St w N D K) (a b : ℕ) :
    locN s a b = if onPathB D a b = true ∨ (s.loc b ≠ 0 ∧ (s.loc b < jS s ∨ jS s = K)) then jS s
      else s.loc b := rfl

theorem mem_sort_filter (P : ℕ → Prop) [DecidablePred P] (b : ℕ) :
    b ∈ ((blk D).filter P).sort (· ≤ ·) ↔ b ∈ blk D ∧ P b := by
  rw [Finset.mem_sort, Finset.mem_filter]

theorem len_sort_filter (P : ℕ → Prop) [DecidablePred P] :
    (((blk D).filter P).sort (· ≤ ·)).length = ((blk D).filter P).card := Finset.length_sort _

theorem card_blk_le : (blk D).card ≤ 2 ^ (D + 1) := by simp [blk]

/-- Invariant preservation. `hcap`: level `K` can hold every block. -/
theorem inv_step (hD : 1 ≤ D) (hK : 2 ≤ K) (hcap : 2 ^ (D + 1) ≤ D * 2 ^ (K - 1))
    (s : St w N D K) (hs : Inv s) (q : Req w N) (ha : (q.addr : ℕ) / 64 < 2 ^ D)
    (v : Fin (r s) → ℕ) (hv : v ∈ Vpub (kk s) (nn D K) s.R) :
    Inv (stepR s q (newR (kk s) (ee s q.addr) s.R v)) := by
  set a : ℕ := (q.addr : ℕ) with ha_def
  have hvalid : ValidR (nn D K) (newR (kk s) (ee s a) s.R v) :=
    valid_newR (ee_lt s hs a) hs.hR (hfresh s hs a) (hdist s hs a ha) hv
  have hpath : ∀ b, onPathB D a b = true → b ∈ blk D := by
    intro b hb; obtain ⟨d, hd, rfl⟩ := (onPathB_iff a b).mp hb; exact pid_mem_blk a d ha hd
  by_cases hA : s.t + 1 = 2 ^ (K - 1)
  · -- top rebuild
    have hj : jS s = K := jOf_top s.t hA
    have hloc' : ∀ b, locN s a b = if onPathB D a b = true ∨ s.loc b ≠ 0 then K else 0 := by
      intro b; rw [locN_def, hj]
      by_cases h1 : onPathB D a b = true
      · simp [h1]
      · by_cases h2 : s.loc b = 0 <;> simp [h1, h2]
    have hfull : ∀ k, full (stepR s q (newR (kk s) (ee s a) s.R v)) k ↔ k = K := by
      intro k
      simp only [full, fullB, stepR, if_pos hA, Nat.zero_mod, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        split_ifs at h2 with h3
        · have : 0 < 2 ^ (k - 1) := by positivity
          simp at h2
        · simp at h2; exact h2.1
      · rintro rfl
        refine ⟨by omega, ?_⟩
        rw [if_neg (by omega)]; simp [hA]
    have hids' : ∀ k, idsN s a k = if k = K then ((blk D).filter fun b => locN s a b = K).sort (· ≤ ·)
        else [] := by
      intro k; unfold idsN; rw [hj]; split_ifs <;> first | rfl | omega
    have hnz : ∀ b, locN s a b ≠ 0 → locN s a b = K ∧ b ∈ blk D := by
      intro b hb
      rw [hloc'] at hb ⊢
      split_ifs at hb ⊢ with h
      · refine ⟨rfl, ?_⟩
        rcases h with h | h
        · exact hpath b h
        · exact (hs.hloc b h).1
      · exact absurd rfl hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (if s.t + 1 = 2 ^ (K - 1) then 0 else s.t + 1) < 2 ^ (K - 1)
      rw [if_pos hA]; positivity
    · intro b hb
      obtain ⟨h1, h2⟩ := hnz b hb
      exact ⟨h2, by show locN s a b ≤ K; omega, by show full _ (locN s a b); rw [h1, hfull]⟩
    · intro b hb h4
      change locN s a b ≠ 0 at hb
      show locN s a (b / 2) ≠ 0 ∧ locN s a (b / 2) ≤ locN s a b
      have hb' := (hnz b hb).1
      have : onPathB D a (b / 2) = true ∨ s.loc (b / 2) ≠ 0 := by
        have hb2 := hb; rw [hloc'] at hb2
        split_ifs at hb2 with h
        · rcases h with h | h
          · exact Or.inl (onPath_parent a b ha h h4)
          · exact Or.inr (hs.hclos b h h4).1
        · exact absurd rfl hb2
      rw [hloc' (b / 2), if_pos this]; show K ≠ 0 ∧ K ≤ locN s a b; omega
    · intro k; show (idsN s a k).Nodup; rw [hids']; split_ifs
      · exact Finset.sort_nodup _ _
      · exact List.nodup_nil
    · intro k hk; show idsN s a k = []; rw [hids', if_neg]; rwa [hfull] at hk
    · intro k b hb
      change b ∈ idsN s a k at hb
      show locN s a b ≠ 0 ∧ locN s a b ≤ k
      rw [hids'] at hb; split_ifs at hb with hk
      · rw [mem_sort_filter] at hb; omega
      · simp at hb
    · intro b hb
      show b ∈ idsN s a (locN s a b)
      obtain ⟨h1, h2⟩ := hnz b hb
      rw [hids', if_pos h1, mem_sort_filter]; exact ⟨h2, h1⟩
    · intro k hk hkK
      show ((blk D).filter fun b => locN s a b ≠ 0 ∧ locN s a b ≤ k).card ≤ _
      rw [Finset.card_eq_zero.mpr]; · exact Nat.zero_le _
      rw [Finset.filter_eq_empty_iff]; intro b _ ⟨h1, h2⟩; have := (hnz b h1).1; omega
    · intro k hk
      rw [hfull] at hk
      show (idsN s a k).length ≤ _
      rw [hids', if_pos hk, len_sort_filter, hk]
      calc _ ≤ (blk D).card := Finset.card_filter_le _ _
        _ ≤ _ := card_blk_le.trans hcap
    · exact validR_filter hvalid _
    · intro x hx
      have := (Finset.mem_filter.mp hx).2
      rw [hj] at this; have := x.1.2; omega
  · -- ordinary rebuild of level `j < K`
    obtain ⟨hj1, hjK, hdj, hndj⟩ := jOf_facts s.t hs.ht hA
    set j := jS s with hj_def
    have hjj : jOf K s.t = j := rfl
    rw [hjj] at hj1 hjK hdj hndj
    have hjne : j ≠ K := by omega
    have ht' : (stepR s q (newR (kk s) (ee s a) s.R v)).t = s.t + 1 := by simp [stepR, hA]
    have htop' : (stepR s q (newR (kk s) (ee s a) s.R v)).top = s.top := by simp [stepR, hA]
    have hfull : ∀ k, full (stepR s q (newR (kk s) (ee s a) s.R v)) k ↔ k = j ∨ (j < k ∧ full s k) := by
      intro k; unfold full; rw [ht', htop']; exact fullB_succ s.t s.top j hj1 hjK hdj hndj k
    have hnfj : ¬ full s j := by
      unfold full; rw [not_full_j s.t s.top j hj1 hjK hdj hndj]; simp
    have hlocj : ∀ b, s.loc b ≠ 0 → s.loc b ≠ j := by
      intro b hb he; apply hnfj; rw [← he]; exact (hs.hloc b hb).2.2
    have hloc' : ∀ b, locN s a b = if onPathB D a b = true ∨ (s.loc b ≠ 0 ∧ s.loc b < j) then j
        else s.loc b := by
      intro b; rw [locN_def]
      by_cases h1 : onPathB D a b = true
      · rw [if_pos (Or.inl h1), if_pos (Or.inl h1)]
      · simp only [h1, ← hj_def, hjne, or_false]
    have hcases : ∀ b, locN s a b ≠ 0 → (locN s a b = j ∧ b ∈ blk D) ∨
        (locN s a b = s.loc b ∧ s.loc b ≠ 0 ∧ j < s.loc b ∧ onPathB D a b = false) := by
      intro b hb
      rw [hloc'] at hb ⊢
      split_ifs at hb ⊢ with h
      · left; refine ⟨rfl, ?_⟩
        rcases h with h | h
        · exact hpath b h
        · exact (hs.hloc b h.1).1
      · right
        push Not at h
        have := hlocj b hb
        refine ⟨rfl, hb, ?_, ?_⟩
        · have := h.2 hb; omega
        · simpa using h.1
    have hge : ∀ b, locN s a b ≠ 0 → j ≤ locN s a b := by
      intro b hb; rcases hcases b hb with ⟨h, _⟩ | ⟨h, _, h2, _⟩ <;> omega
    have hids' : ∀ k, idsN s a k = if k = j then ((blk D).filter fun b => locN s a b = j).sort (· ≤ ·)
        else if k < j then [] else s.ids k := by
      intro k; unfold idsN; rw [← hj_def]; simp only [hjne, or_false]
    have hpathj : ∀ b, onPathB D a b = true → locN s a b = j := by
      intro b hb; rw [hloc', if_pos (Or.inl hb)]
    -- the count bound at every `k ≥ j`
    have hcnt' : ∀ k, j ≤ k → k < K →
        ((blk D).filter fun b => locN s a b ≠ 0 ∧ locN s a b ≤ k).card ≤ D * ((s.t + 1) % 2 ^ k) := by
      intro k hjk hkK
      have hnk : ¬ 2 ^ k ∣ s.t + 1 := fun h => hndj (Nat.dvd_trans (Nat.pow_dvd_pow 2 hjk) h)
      rw [mod_succ s.t k hnk]
      calc _ ≤ ((blk D).filter fun b => onPathB D a b = true).card +
              ((blk D).filter fun b => s.loc b ≠ 0 ∧ s.loc b ≤ k).card := by
            refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
            intro b hb
            simp only [Finset.mem_filter, Finset.mem_union] at hb ⊢
            obtain ⟨hb0, h1, h2⟩ := hb
            rw [hloc'] at h1 h2
            split_ifs at h1 h2 with h
            · rcases h with h | h
              · exact Or.inl ⟨hb0, h⟩
              · exact Or.inr ⟨hb0, h.1, by omega⟩
            · exact Or.inr ⟨hb0, h1, h2⟩
        _ ≤ D + D * (s.t % 2 ^ k) := by
            gcongr
            · exact card_path a
            · exact hs.hcnt k (by omega) hkK
        _ = D * (s.t % 2 ^ k + 1) := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht']; have := hs.ht; omega
    · intro b hb
      change locN s a b ≠ 0 at hb
      show b ∈ blk D ∧ locN s a b ≤ K ∧ full _ (locN s a b)
      rw [hfull]
      rcases hcases b hb with ⟨h1, h2⟩ | ⟨h1, h2, h3, _⟩
      · exact ⟨h2, by omega, Or.inl h1⟩
      · have := hs.hloc b h2
        rw [h1]; exact ⟨this.1, this.2.1, Or.inr ⟨h3, this.2.2⟩⟩
    · intro b hb h4
      change locN s a b ≠ 0 at hb
      show locN s a (b / 2) ≠ 0 ∧ locN s a (b / 2) ≤ locN s a b
      by_cases hp : onPathB D a b = true
      · rw [hpathj b hp, hpathj _ (onPath_parent a b ha hp h4)]; omega
      · have hb0 : s.loc b ≠ 0 := by
          intro h0; apply hb; rw [hloc', if_neg]; · exact h0
          rintro (h | h); · exact hp h
          · exact h.1 h0
        obtain ⟨hp1, hp2⟩ := hs.hclos b hb0 h4
        rw [hloc' (b / 2)]
        split_ifs with hc
        · exact ⟨by omega, hge b hb⟩
        · refine ⟨hp1, ?_⟩
          rw [hloc' b, if_neg]
          · exact hp2
          · rintro (h | h); · exact hp h
            · push Not at hc; have := hc.2 hp1; omega
    · intro k; show (idsN s a k).Nodup; rw [hids']; split_ifs
      · exact Finset.sort_nodup _ _
      · exact List.nodup_nil
      · exact hs.hnodup k
    · intro k hk; show idsN s a k = []
      rw [hfull] at hk; push Not at hk
      rw [hids', if_neg hk.1]
      split_ifs with h
      · rfl
      · exact hs.hempty k (hk.2 (by omega))
    · intro k b hb
      change b ∈ idsN s a k at hb
      show locN s a b ≠ 0 ∧ locN s a b ≤ k
      rw [hids'] at hb; split_ifs at hb with hk hk2
      · rw [mem_sort_filter] at hb; omega
      · simp at hb
      · obtain ⟨h1, h2⟩ := hs.hids k b hb
        rw [hloc']; split_ifs <;> omega
    · intro b hb
      change locN s a b ≠ 0 at hb
      show b ∈ idsN s a (locN s a b)
      rcases hcases b hb with ⟨h1, h2⟩ | ⟨h1, h2, h3, _⟩
      · rw [hids', if_pos h1, mem_sort_filter]; exact ⟨h2, h1⟩
      · rw [hids', h1, if_neg (by omega), if_neg (by omega)]; exact hs.hmem b h2
    · intro k hk hkK
      show ((blk D).filter fun b => locN s a b ≠ 0 ∧ locN s a b ≤ k).card ≤ D * ((stepR s q _).t % 2 ^ k)
      rw [ht']
      rcases Nat.lt_or_ge k j with hkj | hkj
      · rw [Finset.card_eq_zero.mpr]; · exact Nat.zero_le _
        rw [Finset.filter_eq_empty_iff]; intro b _ ⟨h1, h2⟩; have := hge b h1; omega
      · exact hcnt' k hkj hkK
    · intro k hk
      rw [hfull] at hk
      show (idsN s a k).length ≤ _
      rcases hk with rfl | ⟨hjk, hk⟩
      · rw [hids', if_pos rfl, len_sort_filter]
        calc _ ≤ ((blk D).filter fun b => locN s a b ≠ 0 ∧ locN s a b ≤ j).card := by
              apply Finset.card_le_card; intro b hb; simp only [Finset.mem_filter] at hb ⊢
              exact ⟨hb.1, by rw [hb.2]; omega, by rw [hb.2]⟩
          _ ≤ D * ((s.t + 1) % 2 ^ j) := hcnt' j le_rfl hjK
          _ = D * 2 ^ (j - 1) := by rw [mod_at_j s.t j hj1 hdj hndj]
      · rw [hids', if_neg (by omega), if_neg (by omega)]; exact hs.hlen k hk
    · exact validR_filter hvalid _
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      change j < x.1.val at hx2
      show full _ x.1 ∧ ((∃ h : x.2.1 < (idsN s a x.1).length, locN s a ((idsN s a x.1)[x.2.1]) ≠ x.1) ∨
        ((idsN s a x.1).length ≤ x.2.1 ∧ x.2.1 < (idsN s a x.1).length + D * age K (stepR s q _).t x.1))
      have hidsx : idsN s a x.1 = s.ids x.1 := by rw [hids', if_neg (by omega), if_neg (by omega)]
      rw [hidsx, ht', age_succ s.t j x.1 hj1 hndj hx2, hfull]
      have hneq : ∀ b, s.loc b ≠ x.1.val → locN s a b ≠ x.1.val := by
        intro b hb; rw [hloc']; split_ifs <;> omega
      rcases mem_newR.mp hx1 with hx | ⟨i, rfl⟩
      · obtain ⟨hf, hrel⟩ := hs.hRel x hx
        refine ⟨Or.inr ⟨hx2, hf⟩, ?_⟩
        rcases hrel with ⟨hlt, hne⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hlt, hneq _ hne⟩
        · right; constructor <;> nlinarith
      · simp only [kk_val] at hx2 ⊢
        refine ⟨Or.inr ⟨hx2, kN_full s i⟩, ?_⟩
        show (∃ h : ee s a i < (s.ids (kN s i)).length, _) ∨ _
        have hjdl := jd_lt s i
        unfold ee eeN
        split_ifs with h
        · have hb : s.loc (pid D a (D - 1 - jd s i)) ≠ 0 := by rw [h]; omega
          have hm := hs.hmem _ hb; rw [h] at hm
          left
          refine ⟨List.idxOf_lt_length_iff.mpr hm, ?_⟩
          rw [List.getElem_idxOf, hpathj _ ((onPathB_iff a _).mpr ⟨_, by omega, rfl⟩)]; omega
        · right; constructor <;> nlinarith

/-! ### Initial state -/

def s0 (w N D K : ℕ) : St w N D K where
  t := 0
  top := false
  dat := fun _ => Word.zero w
  loc := fun _ => 0
  ids := fun _ => []
  R := ∅

theorem inv_s0 : Inv (s0 w N D K) := by
  refine ⟨by simp [s0], by simp [s0], by simp [s0], by simp [s0], by simp [s0], by simp [s0],
    by simp [s0], ?_, ?_, ⟨by simp [s0], by simp [s0]⟩, by simp [s0]⟩
  · intro k _ _; simp [s0]
  · intro k hk
    exfalso
    simp only [full, fullB, s0, Nat.zero_mod, Bool.and_eq_true, decide_eq_true_eq] at hk
    split_ifs at hk
    · have : 0 < 2 ^ (k - 1) := by positivity
      simp at hk
    · simp at hk

end PerfORAM.Abs

end


-- ===== Solutions.OptCompact.Circ =====
section

/-! Reusable circuit-composition library for `OblivCircuit`. -/

namespace OptCompactLib

open OblivCircuit

section Basic

variable {W : Type}

/-- Deterministic run: every gate applied with random value `0`. -/
noncomputable def runD : Circuit W → (ℕ → W) → (ℕ → W)
  | [], mem => mem
  | g :: c, mem => runD c (g.apply mem ⟨0, g.m_pos⟩)

theorem run_eq_runD : ∀ (c : Circuit W), c.Deterministic → ∀ t mem,
    c.run t mem = runD c mem
  | [], _, _, _ => rfl
  | g :: c, h, t, mem => by
    have hg : g.m = 1 := h g (by simp)
    have ht : t.1 = ⟨0, g.m_pos⟩ := Fin.ext (by have := t.1.2; omega)
    show Circuit.run c t.2 (g.apply mem t.1) = runD c (g.apply mem ⟨0, g.m_pos⟩)
    rw [ht]
    exact run_eq_runD c (fun g' hg' => h g' (by simp [hg'])) t.2 _

theorem runD_nil (mem : ℕ → W) : runD ([] : Circuit W) mem = mem := rfl

theorem runD_append : ∀ (c₁ c₂ : Circuit W) mem, runD (c₁ ++ c₂) mem = runD c₂ (runD c₁ mem)
  | [], _, _ => rfl
  | g :: c, c₂, mem => runD_append c c₂ _

theorem cost_append (c₁ c₂ : Circuit W) :
    Circuit.cost (c₁ ++ c₂) = Circuit.cost c₁ + Circuit.cost c₂ := by
  simp [Circuit.cost]

theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl

theorem det_append {c₁ c₂ : Circuit W} (h₁ : Circuit.Deterministic c₁)
    (h₂ : Circuit.Deterministic c₂) : Circuit.Deterministic (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem arity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : Circuit.MaxArity c₁ K)
    (h₂ : Circuit.MaxArity c₂ K) : Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem det_nil : Circuit.Deterministic ([] : Circuit W) := fun _ h => by simp at h
theorem arity_nil (K : ℕ) : Circuit.MaxArity ([] : Circuit W) K := fun _ h => by simp at h

/-- Concatenation of a list of circuits. -/
def seqC (cs : List (Circuit W)) : Circuit W := cs.flatten

theorem runD_seqC : ∀ (cs : List (Circuit W)) mem,
    runD (seqC cs) mem = cs.foldl (fun m c => runD c m) mem
  | [], _ => rfl
  | c :: cs, mem => by
    simp only [seqC, List.flatten_cons, List.foldl_cons]
    rw [runD_append]; exact runD_seqC cs _

theorem cost_seqC : ∀ (cs : List (Circuit W)),
    Circuit.cost (seqC cs) = (cs.map Circuit.cost).sum
  | [] => rfl
  | c :: cs => by
    simp only [seqC, List.flatten_cons, List.map_cons, List.sum_cons]
    rw [cost_append]; rw [← cost_seqC cs]; rfl

theorem det_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, Circuit.Deterministic c) :
    Circuit.Deterministic (seqC cs) := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc

theorem arity_seqC (cs : List (Circuit W)) {K : ℕ} (h : ∀ c ∈ cs, Circuit.MaxArity c K) :
    Circuit.MaxArity (seqC cs) K := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatten.1 hg
  exact h c hc g hgc

theorem cost_seqC_le (cs : List (Circuit W)) (B : ℕ) (h : ∀ c ∈ cs, Circuit.cost c ≤ B) :
    Circuit.cost (seqC cs) ≤ cs.length * B := by
  rw [cost_seqC]
  have := List.sum_le_card_nsmul (cs.map Circuit.cost) B (by simpa using h)
  simpa using this

end Basic

/-! ## Gates from local memory transformations -/

section GateOf

variable {W : Type} [Inhabited W]

/-- Restrict a memory to the cells in `L` (default elsewhere). -/
def restrictL (L : List ℕ) (mem : ℕ → W) : ℕ → W := fun a => if a ∈ L then mem a else default

/-- A deterministic gate touching exactly the (distinct) cells `L`, which writes to `x ∈ L` the
value `G (mem restricted to L) x`. -/
noncomputable def gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Gate W where
  k := L.length
  addr i := L.get i
  addr_inj := hL.injective_get
  m := 1
  m_pos := one_pos
  f v _ i := G (fun a => if h : a ∈ L then v ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩
      else default) (L.get i)

theorem apply_gateOf (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) ρ :
    (gateOf L hL G).apply mem ρ = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  funext x
  unfold Gate.apply
  have hext : (fun a => if h : a ∈ L then (fun i => mem (L.get i))
      ⟨L.idxOf a, List.idxOf_lt_length_iff.2 h⟩ else default) = restrictL L mem := by
    funext a; unfold restrictL
    by_cases h : a ∈ L
    · simp only [h, dite_true, if_true, List.get_eq_getElem]
      rw [List.getElem_idxOf]
    · simp [h]
  by_cases hx : ∃ i, (gateOf L hL G).addr i = x
  · rw [dif_pos hx]
    have hspec := Classical.choose_spec hx
    have hxL : x ∈ L := by
      obtain ⟨i, hi⟩ := hx; rw [← hi]; exact List.get_mem L i
    rw [if_pos hxL]
    refine Eq.trans (congrArg (G _) hspec) ?_
    exact congrArg (fun F => G F x) hext
  · rw [dif_neg hx]
    have hxL : x ∉ L := by
      intro hxL; apply hx
      obtain ⟨i, hi⟩ := List.get_of_mem hxL
      exact ⟨i, hi⟩
    rw [if_neg hxL]

/-- A one-gate circuit. -/
noncomputable def opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) : Circuit W :=
  [gateOf L hL G]

theorem runD_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G (restrictL L mem) x else mem x := by
  simp only [opC, runD]; rw [apply_gateOf]

theorem cost_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.cost (opC L hL G) = L.length := by simp [opC, Circuit.cost, gateOf]

theorem det_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) :
    Circuit.Deterministic (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg; rfl

theorem arity_opC (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) {K : ℕ}
    (hK : L.length ≤ K) : Circuit.MaxArity (opC L hL G) K := by
  intro g hg; simp [opC] at hg; subst hg; exact hK

/-- If `G` reads only cells of `L`, the restriction is invisible. -/
theorem runD_opC_of_reads (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W))
    (hG : ∀ mem x, x ∈ L → G (restrictL L mem) x = G mem x) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G mem x else mem x := by
  rw [runD_opC]; funext x; split_ifs with h
  · exact hG mem x h
  · rfl

/-! ### Conditional swap of two cells -/

/-- Conditionally swap cells `a` and `b`, if `P` holds of the contents of the cells `ctrl`. -/
noncomputable def cswapG (ctrl : List ℕ) (P : List W → Bool) (a b : ℕ) :
    (ℕ → W) → (ℕ → W) := fun mem x =>
  if P (ctrl.map mem) then (if x = a then mem b else if x = b then mem a else mem x) else mem x

theorem cswapG_reads (L ctrl : List ℕ) (P : List W → Bool) (a b : ℕ)
    (hc : ∀ c ∈ ctrl, c ∈ L) (ha : a ∈ L) (hb : b ∈ L) (mem : ℕ → W) (x : ℕ) (hx : x ∈ L) :
    cswapG ctrl P a b (restrictL L mem) x = cswapG ctrl P a b mem x := by
  have hmap : ctrl.map (restrictL L mem) = ctrl.map mem := by
    apply List.map_congr_left; intro c hcm; simp [restrictL, hc c hcm]
  unfold cswapG; rw [hmap]
  simp only [restrictL, ha, hb, hx, if_true]

/-- One-gate conditional swap circuit on cells `L ⊇ ctrl ∪ {a, b}`. -/
noncomputable def cswapC (L : List ℕ) (hL : L.Nodup) (ctrl : List ℕ) (P : List W → Bool)
    (a b : ℕ) : Circuit W := opC L hL (cswapG ctrl P a b)

theorem runD_cswapC (L : List ℕ) (hL : L.Nodup) (ctrl : List ℕ) (P : List W → Bool) (a b : ℕ)
    (hc : ∀ c ∈ ctrl, c ∈ L) (ha : a ∈ L) (hb : b ∈ L) (mem : ℕ → W) :
    runD (cswapC L hL ctrl P a b) mem = cswapG ctrl P a b mem := by
  unfold cswapC
  rw [runD_opC_of_reads L hL _ (fun m x hx => cswapG_reads L ctrl P a b hc ha hb m x hx)]
  funext x; split_ifs with hx
  · rfl
  · unfold cswapG
    have h1 : x ≠ a := fun h => hx (h ▸ ha)
    have h2 : x ≠ b := fun h => hx (h ▸ hb)
    simp [h1, h2]

end GateOf

end OptCompactLib

end


-- ===== Solutions.OptCompact.Rec =====
section

/-! Record layer: memories viewed as arrays of `s`-word records, and conditional record swaps. -/

namespace OptCompactLib

open OblivCircuit

instance instInhabitedWord (w : ℕ) : Inhabited (Word w) := ⟨Word.zero w⟩

section Layout

variable {W : Type}

/-- Memory laid out from a record-indexed memory `M : ℕ → Fin s → W`. -/
def lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) : ℕ → W := fun a => M (a / s) ⟨a % s, Nat.mod_lt _ hs⟩

/-- Record-indexed view of a memory. -/
def unlay (s : ℕ) (mem : ℕ → W) : ℕ → Fin s → W := fun r j => mem (s * r + j)

theorem lay_apply {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) (r : ℕ) (j : Fin s) :
    lay hs M (s * r + j) = M r j := by
  unfold lay
  have h1 : (s * r + j) / s = r := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.2]; simp
  have h2 : (s * r + j) % s = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  congr 1
  · exact Fin.ext h2

theorem lay_unlay {s : ℕ} (hs : 0 < s) (mem : ℕ → W) : lay hs (unlay s mem) = mem := by
  funext a; unfold lay unlay; simp only; rw [Nat.div_add_mod]

theorem unlay_lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) : unlay s (lay hs M) = M := by
  funext r j; unfold unlay; exact lay_apply hs M r j

theorem lay_inj {s : ℕ} (hs : 0 < s) {M M' : ℕ → Fin s → W} (h : lay hs M = lay hs M') :
    M = M' := by
  rw [← unlay_lay hs M, ← unlay_lay hs M', h]

/-- Extend an array of `n` records by zero records. -/
def extZ {w s n : ℕ} (x : Fin n → Rec w s) : ℕ → Rec w s := fun r =>
  if h : r < n then x ⟨r, h⟩ else fun _ => Word.zero w

theorem loadRecs_eq_lay {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) :
    loadRecs x = lay hs (extZ x) := by
  funext a
  unfold loadRecs lay extZ
  by_cases h : a < s * n
  · have h' : a / s < n := (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; exact h)
    rw [dif_pos h, dif_pos h']
  · have h' : ¬ a / s < n := by
      intro h'; apply h
      have := Nat.div_add_mod a s
      have : a % s < s := Nat.mod_lt _ hs
      nlinarith
    rw [dif_neg h, dif_neg h']

theorem readRecs_lay {w s : ℕ} (hs : 0 < s) (n : ℕ) (M : ℕ → Rec w s) :
    readRecs w s n 0 (lay hs M) = fun i : Fin n => M i := by
  funext i j; unfold readRecs; rw [Nat.zero_add]; exact lay_apply hs M i j

theorem readRecs_lay_base {w s : ℕ} (hs : 0 < s) (n b : ℕ) (M : ℕ → Rec w s) :
    readRecs w s n (s * b) (lay hs M) = fun i : Fin n => M (b + i) := by
  funext i j; unfold readRecs
  rw [show s * b + s * (i : ℕ) + (j : ℕ) = s * (b + i) + j by ring]; exact lay_apply hs M _ j

theorem readRecs_loadRecs {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) :
    readRecs w s n 0 (loadRecs x) = x := by
  rw [loadRecs_eq_lay hs, readRecs_lay]; funext i; simp [extZ, i.2]

end Layout

section Swap

variable {W : Type}

theorem divmod_rec {s : ℕ} (hs : 0 < s) (r : ℕ) (j : Fin s) :
    (s * r + j) / s = r ∧ (s * r + j) % s = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.2]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]

/-- Swap the contents of cells `a` and `b`. -/
def swapCells (a b : ℕ) (mem : ℕ → W) : ℕ → W := fun x =>
  if x = a then mem b else if x = b then mem a else mem x

/-- Swap word `j` of records `i` and `k`. -/
def swapWord {s : ℕ} (i k : ℕ) (j : Fin s) (M : ℕ → Fin s → W) : ℕ → Fin s → W := fun r j' =>
  if j' = j ∧ r = i then M k j else if j' = j ∧ r = k then M i j else M r j'

theorem swapCells_lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) (i k : ℕ) (hik : i ≠ k)
    (j : Fin s) : swapCells (s * i + j) (s * k + j) (lay hs M) = lay hs (swapWord i k j M) := by
  rw [← lay_unlay hs (swapCells (s * i + j) (s * k + j) (lay hs M))]
  congr 1
  funext r j'
  unfold unlay swapCells swapWord
  have key : ∀ r' (j'' : Fin s), s * r + j' = s * r' + j'' ↔ r = r' ∧ j' = j'' := by
    intro r' j''
    constructor
    · intro h
      have h1 : (s * r + j') / s = (s * r' + j'') / s := by rw [h]
      have h2 : (s * r + j') % s = (s * r' + j'') % s := by rw [h]
      rw [(divmod_rec hs r j').1, (divmod_rec hs r' j'').1] at h1
      rw [(divmod_rec hs r j').2, (divmod_rec hs r' j'').2] at h2
      exact ⟨by omega, Fin.ext h2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h1 : r = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [lay_apply, if_true, and_self]
  · by_cases h2 : r = k ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := h2
      have : ¬ (s * r + j' = s * i + j') := fun h => hik ((key i j').1 h).1.symm
      simp only [this, if_false, lay_apply, if_true, and_self]
      simp [hik.symm]
    · have e1 : ¬ (s * r + j' = s * i + j) := fun h => h1 ((key i j).1 h)
      have e2 : ¬ (s * r + j' = s * k + j) := fun h => h2 ((key k j).1 h)
      rw [if_neg e1, if_neg e2, lay_apply]
      rw [if_neg (fun h => h1 ⟨h.2, h.1⟩), if_neg (fun h => h2 ⟨h.2, h.1⟩)]

/-- Swap all words in `js` of records `i` and `k`. -/
def swapWords {s : ℕ} (i k : ℕ) (js : List (Fin s)) (M : ℕ → Fin s → W) : ℕ → Fin s → W :=
  js.foldl (fun M j => swapWord i k j M) M

theorem swapWords_apply {s : ℕ} (i k : ℕ) (hik : i ≠ k) :
    ∀ (js : List (Fin s)), js.Nodup → ∀ (M : ℕ → Fin s → W) r j',
    swapWords i k js M r j' =
      if j' ∈ js ∧ r = i then M k j' else if j' ∈ js ∧ r = k then M i j' else M r j'
  | [], _, M, r, j' => by simp [swapWords]
  | j :: js, hnd, M, r, j' => by
    have hj : j ∉ js := (List.nodup_cons.1 hnd).1
    have ih := swapWords_apply i k hik js (List.nodup_cons.1 hnd).2
    show swapWords i k js (swapWord i k j M) r j' = _
    rw [ih]
    unfold swapWord
    by_cases hj' : j' = j
    · subst hj'; simp [hj]
    · by_cases hm : j' ∈ js <;> by_cases hr : r = i <;> by_cases hr2 : r = k <;>
        simp_all [Ne.symm hik]

theorem swapWords_all {s : ℕ} (i k : ℕ) (hik : i ≠ k) (js : List (Fin s)) (hnd : js.Nodup)
    (hall : ∀ j, j ∈ js) (M : ℕ → Fin s → W) :
    swapWords i k js M = M ∘ Equiv.swap i k := by
  funext r j'
  rw [swapWords_apply i k hik js hnd]
  simp only [hall, true_and, Function.comp]
  by_cases hr : r = i
  · subst hr; simp
  · by_cases hr2 : r = k
    · subst hr2; simp [hr]
    · rw [Equiv.swap_apply_of_ne_of_ne hr hr2]; simp [hr, hr2]

end Swap

/-! ## Conditional record swap circuit -/

section RecSwap

variable {w : ℕ}

/-- Predicate on the first two control words. -/
def pred2 (P : Word w → Word w → Bool) : List (Word w) → Bool := fun l =>
  P (l.getD 0 default) (l.getD 1 default)

/-- Cells of the gate swapping word `j` of records `i`, `k` (controlled by their headers). -/
def cellsJ (s i k j : ℕ) : List ℕ :=
  if j = 0 then [s * i, s * k] else [s * i, s * k, s * i + j, s * k + j]

theorem cellsJ_nodup {s i k j : ℕ} (hik : i ≠ k) (hj : j < s) : (cellsJ s i k j).Nodup := by
  unfold cellsJ
  have hs : 0 < s := by omega
  have hne : s * i ≠ s * k := fun h => hik (Nat.eq_of_mul_eq_mul_left hs h)
  split_ifs with h0
  · simp [hne]
  · have a1 : s * i ≠ s * i + j := by omega
    have a2 : s * i ≠ s * k + j := by
      intro h
      rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
      · have : s * i + s ≤ s * k := by nlinarith
        omega
      · have : s * k + s ≤ s * i := by nlinarith
        omega
    have a3 : s * k ≠ s * i + j := by
      intro h
      rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
      · have : s * i + s ≤ s * k := by nlinarith
        omega
      · have : s * k + s ≤ s * i := by nlinarith
        omega
    have a4 : s * k ≠ s * k + j := by omega
    have a5 : s * i + j ≠ s * k + j := by omega
    simp [hne, a1, a2, a3, a4, a5, h0]

/-- Gate circuit conditionally swapping word `j` of records `i` and `k`. -/
noncomputable def wordSwapC (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) : Circuit (Word w) :=
  if h : i ≠ k ∧ j < s then
    cswapC (cellsJ s i k j) (cellsJ_nodup h.1 h.2) [s * i, s * k] (pred2 P) (s * i + j) (s * k + j)
  else []

/-- Conditional swap of records `i` and `k` (all `s` words), if `P (hdr i) (hdr k)`; the header
is swapped last. -/
noncomputable def recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) : Circuit (Word w) :=
  seqC ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC s i k P j.val))

theorem cost_wordSwapC_le (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) :
    Circuit.cost (wordSwapC (w := w) s i k P j) ≤ 4 := by
  unfold wordSwapC; split_ifs
  · unfold cswapC; rw [cost_opC]; unfold cellsJ; split_ifs <;> simp
  · simp [cost_nil]

theorem cost_wordSwapC_le' (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) :
    Circuit.cost (wordSwapC (w := w) s i k P j) ≤ 4 := cost_wordSwapC_le s i k P j

theorem cost_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.cost (recSwapC (w := w) s i k P) ≤ 4 * s := by
  unfold recSwapC
  have := cost_seqC_le ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC (w := w) s i k P j.val)) 4 (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
    exact cost_wordSwapC_le s i k P j)
  rw [List.length_map, List.length_reverse, List.length_finRange] at this; linarith

theorem det_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.Deterministic (recSwapC (w := w) s i k P) := by
  unfold recSwapC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · exact det_opC _ _ _
  · exact det_nil

theorem arity_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.MaxArity (recSwapC (w := w) s i k P) 4 := by
  unfold recSwapC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · apply arity_opC; unfold cellsJ; split_ifs <;> simp
  · exact arity_nil _

theorem runD_wordSwapC {s : ℕ} (hs : 0 < s) (i k : ℕ) (hik : i ≠ k) (P : Word w → Word w → Bool)
    (j : Fin s) (M : ℕ → Rec w s) :
    runD (wordSwapC s i k P j) (lay hs M) =
      lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then swapWord i k j M else M) := by
  unfold wordSwapC
  rw [dif_pos ⟨hik, j.2⟩]
  rw [runD_cswapC]
  · unfold cswapG
    have hc : ([s * i, s * k].map (lay hs M)) = [M i ⟨0, hs⟩, M k ⟨0, hs⟩] := by
      simp only [List.map_cons, List.map_nil]
      have e1 := lay_apply hs M i ⟨0, hs⟩; have e2 := lay_apply hs M k ⟨0, hs⟩
      simp only [Nat.add_zero] at e1 e2; rw [e1, e2]
    rw [hc]
    simp only [pred2, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs with hP
    · rw [← swapCells_lay hs M i k hik j]; rfl
    · rfl
  · intro c hc; unfold cellsJ; split_ifs <;> simp at hc ⊢ <;> omega
  · unfold cellsJ; split_ifs with h0 <;> simp [h0]
  · unfold cellsJ; split_ifs with h0 <;> simp [h0]

theorem runD_recSwapC {s : ℕ} (hs : 0 < s) (i k : ℕ) (hik : i ≠ k) (P : Word w → Word w → Bool)
    (M : ℕ → Rec w s) :
    runD (recSwapC s i k P) (lay hs M) =
      lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then M ∘ Equiv.swap i k else M) := by
  have gen : ∀ (js : List (Fin s)), js.Nodup → (∀ j ∈ js.dropLast, j.val ≠ 0) →
      ∀ M : ℕ → Rec w s,
      runD (seqC (js.map (fun j : Fin s => wordSwapC s i k P j.val))) (lay hs M) =
        lay hs (if P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩) then swapWords i k js M else M) := by
    intro js
    induction js with
    | nil => intro _ _ M; split_ifs <;> rfl
    | cons j js ih =>
      intro hnd hnz M
      simp only [List.map_cons, seqC, List.flatten_cons]
      rw [runD_append]
      rw [runD_wordSwapC hs i k hik P j M]
      have ih' := ih (List.nodup_cons.1 hnd).2
      by_cases hP : P (M i ⟨0, hs⟩) (M k ⟨0, hs⟩)
      · rw [if_pos hP]
        cases js with
        | nil =>
          simp only [List.map_nil]
          show lay hs (swapWord i k j M) = _
          rw [if_pos hP]; rfl
        | cons j2 js2 =>
          have hj0 : j.val ≠ 0 := hnz j (by simp)
          have hnz' : ∀ j' ∈ (j2 :: js2).dropLast, j'.val ≠ 0 := by
            intro j' hj'; apply hnz; simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hj'
          have := ih' hnz' (swapWord i k j M)
          unfold seqC at this; rw [this]
          have h0 : ∀ r, swapWord i k j M r ⟨0, hs⟩ = M r ⟨0, hs⟩ := by
            intro r; unfold swapWord
            have : (⟨0, hs⟩ : Fin s) ≠ j := fun h => hj0 (congrArg Fin.val h).symm
            simp [this]
          rw [h0, h0, if_pos hP, if_pos hP]
          rfl
      · rw [if_neg hP]
        cases js with
        | nil => simp only [List.map_nil]; rw [if_neg hP]; rfl
        | cons j2 js2 =>
          have hnz' : ∀ j' ∈ (j2 :: js2).dropLast, j'.val ≠ 0 := by
            intro j' hj'; apply hnz; simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hj'
          have := ih' hnz' M
          unfold seqC at this; rw [this, if_neg hP, if_neg hP]
  unfold recSwapC
  rw [gen (List.finRange s).reverse (List.nodup_reverse.2 (List.nodup_finRange s))]
  · split_ifs with hP
    · congr 1
      exact swapWords_all i k hik _ (List.nodup_reverse.2 (List.nodup_finRange s))
        (fun j => by simp) M
    · rfl
  · intro j hj
    rw [List.dropLast_reverse] at hj
    simp only [List.mem_reverse] at hj
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [List.finRange_succ, List.tail_cons] at hj
    simp only [List.mem_map] at hj
    obtain ⟨a, -, rfl⟩ := hj
    simp

end RecSwap

end OptCompactLib

end


-- ===== Solutions.OptCompact.Sort =====
section

/-! Oblivious sorting of records from Girving's AKS network (Theorem 4.1). -/

namespace OptCompactLib

open OblivCircuit OptCompact

section SortNet

variable {w s n : ℕ}

theorem extZ_swap (x : Fin n → Rec w s) (a b : Fin n) :
    extZ x ∘ Equiv.swap (a : ℕ) (b : ℕ) = extZ (x ∘ Equiv.swap a b) := by
  funext r
  simp only [Function.comp]
  by_cases ha : r = a
  · subst ha; simp [extZ, Equiv.swap_apply_left]
  · by_cases hb : r = b
    · subst hb; simp [extZ, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      unfold extZ
      split_ifs with h
      · have ha' : (⟨r, h⟩ : Fin n) ≠ a := fun e => ha (congrArg Fin.val e ▸ rfl)
        have hb' : (⟨r, h⟩ : Fin n) ≠ b := fun e => hb (congrArg Fin.val e ▸ rfl)
        simp [Equiv.swap_apply_of_ne_of_ne ha' hb']
      · rfl

/-- The record-level action of a comparator: swap records `i < j` if `key j < key i`. -/
def recAct (hs : 0 < s) (key : Word w → ℕ) (c : Comparator n) (y : Fin n → Rec w s) :
    Fin n → Rec w s :=
  if key (header hs (y c.j)) < key (header hs (y c.i)) then y ∘ Equiv.swap c.i c.j else y

/-- Circuit of one comparator. -/
noncomputable def compC (s : ℕ) (key : Word w → ℕ) (c : Comparator n) : Circuit (Word w) :=
  recSwapC s c.i c.j (fun a b => decide (key b < key a))

theorem runD_compC (hs : 0 < s) (key : Word w → ℕ) (c : Comparator n) (y : Fin n → Rec w s) :
    runD (compC s key c) (lay hs (extZ y)) = lay hs (extZ (recAct hs key c y)) := by
  unfold compC
  have hne : (c.i : ℕ) ≠ c.j := Nat.ne_of_lt c.h
  rw [runD_recSwapC hs _ _ hne]
  have e1 : extZ y c.i = y c.i := by simp [extZ]
  have e2 : extZ y c.j = y c.j := by simp [extZ]
  rw [e1, e2]
  unfold recAct header
  split_ifs with h1 h2 h2
  · rw [extZ_swap]
  · simp at h1; omega
  · simp at h1; omega
  · rfl

/-- Circuit of a list of comparators. -/
noncomputable def netC (s : ℕ) (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit (Word w) := seqC (cs.map (compC s key))

theorem runD_netC (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    runD (netC s key cs) (lay hs (extZ y)) =
      lay hs (extZ (cs.foldl (fun y c => recAct hs key c y) y))
  | [], y => rfl
  | c :: cs, y => by
    unfold netC; simp only [List.map_cons, seqC, List.flatten_cons, List.foldl_cons]
    rw [runD_append, runD_compC]
    exact runD_netC hs key cs _

/-- The transposition performed by one comparator on a key vector. -/
def tauOf (c : Comparator n) (k : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  if k c.j < k c.i then Equiv.swap c.i c.j else 1

/-- The permutation performed by a list of comparators on a key vector. -/
def permOf : List (Comparator n) → (Fin n → ℕ) → Equiv.Perm (Fin n)
  | [], _ => 1
  | c :: cs, k => tauOf c k * permOf cs (k ∘ tauOf c k)

theorem fold_recAct_eq (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    cs.foldl (fun y c => recAct hs key c y) y =
      y ∘ permOf cs (fun i => key (header hs (y i)))
  | [], y => by simp [permOf]
  | c :: cs, y => by
    simp only [List.foldl_cons, permOf]
    set k : Fin n → ℕ := fun i => key (header hs (y i)) with hk
    have hτ : recAct hs key c y = y ∘ tauOf c k := by
      unfold recAct tauOf; split_ifs <;> simp_all
    rw [hτ, fold_recAct_eq hs key cs]
    have : (fun i => key (header hs ((y ∘ ⇑(tauOf c k)) i))) = k ∘ tauOf c k := rfl
    rw [this, Equiv.Perm.coe_mul]; rfl

theorem keys_fold_recAct (hs : 0 < s) (key : Word w → ℕ) :
    ∀ (cs : List (Comparator n)) (y : Fin n → Rec w s),
    (fun i => key (header hs ((cs.foldl (fun y c => recAct hs key c y) y) i))) =
      cs.foldl (fun acc c => c.apply acc) (fun i => key (header hs (y i)))
  | [], y => rfl
  | c :: cs, y => by
    simp only [List.foldl_cons]
    rw [keys_fold_recAct hs key cs]
    congr 1
    funext t
    unfold recAct Comparator.apply
    have hij : c.i ≠ c.j := ne_of_lt c.h
    split_ifs with h1 h2 h3 h2 h3
    · subst h2; simp [Equiv.swap_apply_left]; omega
    · subst h3; simp [Equiv.swap_apply_right]; omega
    · simp [Equiv.swap_apply_of_ne_of_ne h2 h3]
    · subst h2; simp; omega
    · subst h3; simp; omega
    · rfl

theorem cost_netC_le (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.cost (netC (w := w) s key cs) ≤ cs.length * (4 * s) := by
  unfold netC
  have := cost_seqC_le (cs.map (compC (w := w) s key)) (4 * s) (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
    exact cost_recSwapC _ _ _ _)
  simpa using this

theorem det_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.Deterministic (netC (w := w) s key cs) := by
  unfold netC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact det_recSwapC _ _ _ _

theorem arity_netC (key : Word w → ℕ) (cs : List (Comparator n)) :
    Circuit.MaxArity (netC (w := w) s key cs) 4 := by
  unfold netC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc; exact arity_recSwapC _ _ _ _

theorem MaxArity.mono {W : Type} {c : Circuit W} {K K' : ℕ} (h : Circuit.MaxArity c K)
    (hK : K ≤ K') : Circuit.MaxArity c K' := fun g hg => (h g hg).trans hK

end SortNet

theorem oblivious_sort_main (w s n : ℕ) (hs : 0 < s) (key : Word w → ℕ) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧
      c.cost ≤ 10 ^ 65 * s * n * Nat.clog 2 n ∧
      ∃ σ : (Fin n → ℕ) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (t : c.Tape),
        readRecs w s n 0 (c.run t (loadRecs x)) = x ∘ σ (fun i => key (header hs (x i))) ∧
        IsSortedBy (fun r => key (header hs r)) x (readRecs w s n 0 (c.run t (loadRecs x))) := by
  set cs := (network n).comparators
  refine ⟨netC s key cs, det_netC key cs, MaxArity.mono (arity_netC key cs) (by norm_num), ?_,
    permOf cs, ?_⟩
  · have h1 := cost_netC_le (w := w) (s := s) key cs
    have h2 := network_size_le n
    unfold ComparatorNetwork.size at h2
    calc Circuit.cost (netC s key cs) ≤ cs.length * (4 * s) := h1
      _ ≤ 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s) := Nat.mul_le_mul_right _ h2
      _ ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
        have : 705 * 10 ^ 61 * 4 ≤ 10 ^ 65 := by norm_num
        calc 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s)
            = (705 * 10 ^ 61 * 4) * (s * n * Nat.clog 2 n) := by ring
          _ ≤ 10 ^ 65 * (s * n * Nat.clog 2 n) := Nat.mul_le_mul_right _ this
          _ = _ := by ring
  · intro x t
    have hrun : (netC s key cs).run t (loadRecs x) =
        lay hs (extZ (cs.foldl (fun y c => recAct hs key c y) x)) := by
      rw [run_eq_runD _ (det_netC key cs), loadRecs_eq_lay hs, runD_netC]
    have hread : readRecs w s n 0 ((netC s key cs).run t (loadRecs x)) =
        cs.foldl (fun y c => recAct hs key c y) x := by
      rw [hrun, readRecs_lay]; funext i; simp [extZ]
    rw [hread]
    have hfold := fold_recAct_eq hs key cs x
    refine ⟨hfold, ⟨permOf cs _, hfold⟩, ?_⟩
    have hk := keys_fold_recAct hs key cs x
    have hmono := network_sorts n ℕ (fun i => key (header hs (x i)))
    unfold ComparatorNetwork.exec at hmono
    intro a b hab
    have := hmono hab
    rw [← hk] at this
    exact this

end OptCompactLib

end


-- ===== Solutions.OptShuffle.Basic =====
section

/-! Circuit library: concatenation, gate frame lemmas, uprob lemmas. -/

namespace OptShuffleAux

open OblivCircuit

variable {W : Type}

/-- Tape of a concatenation. -/
def tapeAppend : (c₁ c₂ : Circuit W) → Circuit.Tape (c₁ ++ c₂) ≃ c₁.Tape × c₂.Tape
  | [], c₂ => (Equiv.punitProd _).symm
  | g :: c₁, c₂ =>
      ((Equiv.refl (Fin g.m)).prodCongr (tapeAppend c₁ c₂)).trans
        (Equiv.prodAssoc _ _ _).symm

theorem run_append : (c₁ c₂ : Circuit W) → (t : Circuit.Tape (c₁ ++ c₂)) → (mem : ℕ → W) →
    Circuit.run (c₁ ++ c₂) t mem =
      Circuit.run c₂ (tapeAppend c₁ c₂ t).2 (Circuit.run c₁ (tapeAppend c₁ c₂ t).1 mem)
  | [], c₂, t, mem => rfl
  | g :: c₁, c₂, t, mem => by
      show Circuit.run (c₁ ++ c₂) t.2 (g.apply mem t.1) = _
      rw [run_append c₁ c₂ t.2]
      rfl

theorem cost_append (c₁ c₂ : Circuit W) : Circuit.cost (c₁ ++ c₂) = c₁.cost + c₂.cost := by
  simp [Circuit.cost]

theorem cost_cons (g : Gate W) (c : Circuit W) : Circuit.cost (g :: c) = g.k + c.cost := by
  simp [Circuit.cost]

theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl

theorem maxArity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : c₁.MaxArity K) (h₂ : c₂.MaxArity K) :
    Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]

theorem maxSample_append {c₁ c₂ : Circuit W} {M : ℕ} (h₁ : c₁.MaxSample M)
    (h₂ : c₂.MaxSample M) : Circuit.MaxSample (c₁ ++ c₂) M := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]

theorem maxArity_cons {g : Gate W} {c : Circuit W} {K : ℕ} (hg : g.k ≤ K) (h : c.MaxArity K) :
    Circuit.MaxArity (g :: c) K := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']

theorem maxSample_cons {g : Gate W} {c : Circuit W} {M : ℕ} (hg : g.m ≤ M) (h : c.MaxSample M) :
    Circuit.MaxSample (g :: c) M := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']

theorem maxSample_of_det {c : Circuit W} {M : ℕ} (hM : 1 ≤ M) (h : c.Deterministic) :
    c.MaxSample M := fun g hg => (h g hg).symm ▸ hM

/-! ## Gates -/

theorem Gate.apply_of_not_mem (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (a : ℕ)
    (ha : ∀ i, g.addr i ≠ a) : g.apply mem ρ a = mem a := by
  unfold Gate.apply
  have : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => ha i hi
  simp only [this, dite_false]

theorem Gate.apply_addr (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (i : Fin g.k) :
    g.apply mem ρ (g.addr i) = g.f (fun j => mem (g.addr j)) ρ i := by
  unfold Gate.apply
  have h : ∃ j, g.addr j = g.addr i := ⟨i, rfl⟩
  simp only [h, dite_true]
  congr 1
  exact g.addr_inj (Classical.choose_spec h)

/-! ## Probability -/

theorem uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob
  congr

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Unif =====
section

/-! Uniformity of composed permutations: fiber counting. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-- Number of `true` entries. -/
def cnt {n : ℕ} (B : Fin n → Bool) : ℕ := (univ.filter fun i => B i = true).card

theorem cnt_comp_perm {n : ℕ} (m : Fin n → Bool) (τ : Equiv.Perm (Fin n)) :
    cnt (m ∘ τ) = cnt m := by
  unfold cnt
  refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact τ.injective h
  · intro b hb
    refine ⟨τ.symm b, ?_, by simp⟩
    simpa using hb

theorem uprob_comp_of_fiber {Ω : Type*} [Fintype Ω] {n : ℕ} {α : Type*}
    (Θ : Ω → Equiv.Perm (Fin n)) (K : ℕ) (hK0 : 0 < K)
    (hK : ∀ τ, (univ.filter fun ω => Θ ω = τ).card = K) (x y : Fin n → α) :
    uprob (fun ω => x ∘ Θ ω = y) = uprob (fun τ : Equiv.Perm (Fin n) => x ∘ τ = y) := by
  classical
  rw [uprob_eq, uprob_eq]
  have h1 : (univ.filter fun ω => x ∘ Θ ω = y).card =
      K * (univ.filter fun τ : Equiv.Perm (Fin n) => x ∘ τ = y).card := by
    rw [card_eq_sum_card_fiberwise (f := Θ) (t := univ.filter fun τ => x ∘ τ = y)
      (by intro ω hω; simpa using hω)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun τ hτ => ?_
    rw [filter_filter, ← hK τ]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hτ, h⟩
  have h2 : Fintype.card Ω = K * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := Θ) (t := univ) (by simp)]
    rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun τ _ => ?_
    rw [← hK τ]
  rw [h1, h2]
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  push_cast
  field_simp

/-- Fibers of `(p, t) ↦ β p * σ (A t)` all have the size of a fiber of `A`. -/
theorem fiber_card {n : ℕ} {P T : Type*} [Fintype P] [Fintype T] (m : Fin n → Bool)
    (β : P → Equiv.Perm (Fin n)) (hβinj : Function.Injective β) (hβm : ∀ p, m ∘ β p = m)
    (hβsurj : ∀ ρ : Equiv.Perm (Fin n), m ∘ ρ = m → ∃ p, β p = ρ)
    (A : T → Fin n → Bool) (σ : (Fin n → Bool) → Equiv.Perm (Fin n))
    (hσ : ∀ t, m ∘ σ (A t) = A t)
    (K : ℕ) (hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K)
    (τ : Equiv.Perm (Fin n)) :
    (univ.filter fun q : P × T => β q.1 * σ (A q.2) = τ).card = K := by
  classical
  rw [← hA (m ∘ τ) (cnt_comp_perm m τ)]
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    funext i
    rw [← hq]
    simp only [Function.comp, Equiv.Perm.mul_apply]
    have h1 := congrFun (hβm q.1) (σ (A q.2) i)
    simp only [Function.comp] at h1
    rw [h1]
    exact (congrFun (hσ q.2) i).symm
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have e₁ : β q₁.1 = τ * (σ (A q₁.2))⁻¹ := eq_mul_inv_of_mul_eq h₁
    have e₂ : β q₂.1 = τ * (σ (A q₂.2))⁻¹ := eq_mul_inv_of_mul_eq h₂
    rw [h] at e₁
    exact Prod.ext (hβinj (e₁.trans e₂.symm)) h
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    have hρ : m ∘ ⇑(τ * (σ (A t))⁻¹) = m := by
      funext i
      simp only [Function.comp, Equiv.Perm.mul_apply]
      have h1 := congrFun ht ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h1
      rw [← h1]
      have h2 := congrFun (hσ t) ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h2
      rw [← h2]; simp
    obtain ⟨p, hp⟩ := hβsurj _ hρ
    refine ⟨(p, t), ?_, rfl⟩
    simp [hp]

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Samp =====
section

/-! Sequential sampling of a uniformly random bit vector with a fixed number of ones, and a
counting circuit. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-- The word holding `k mod 2^w`. -/
def wnat (w k : ℕ) : Word w := ⟨k % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩

theorem wnat_val {w k : ℕ} (h : k < 2 ^ w) : (wnat w k).val = k := Nat.mod_eq_of_lt h

/-- The encoding of a bit used by `OptCompact.loadRecsBits`. -/
def bitw (w : ℕ) (b : Bool) : Word w :=
  if b then ⟨1 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ else Word.zero w

theorem cnt_eq_sum {n : ℕ} (B : Fin n → Bool) : cnt B = ∑ i, if B i = true then 1 else 0 := by
  unfold cnt; rw [card_filter]

theorem cnt_cons {k : ℕ} (b : Bool) (B : Fin k → Bool) :
    cnt (Fin.cons b B : Fin (k + 1) → Bool) = (if b = true then 1 else 0) + cnt B := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_succ]
  simp

theorem cnt_le {n : ℕ} (B : Fin n → Bool) : cnt B ≤ n := by
  unfold cnt
  exact (card_filter_le _ _).trans (by simp)

theorem cnt_tail {k : ℕ} (B : Fin (k + 1) → Bool) :
    cnt B = (if B 0 = true then 1 else 0) + cnt (Fin.tail B) := by
  conv_lhs => rw [← Fin.cons_self_tail B]
  exact cnt_cons _ _

theorem two_inj {a b : ℕ} (h : a ≠ b) : Function.Injective (![a, b] : Fin 2 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-! ## Sampling gates -/

/-- Draw `ρ ∈ Fin (k+1)`, write the bit `ρ < r` to cell `a` (`r` = counter in cell `C`) and
decrement the counter when the bit is `1`. -/
def sampGate (w C a k : ℕ) (h : C ≠ a) : Gate (Word w) where
  k := 2
  addr := ![C, a]
  addr_inj := two_inj h
  m := k + 1
  m_pos := Nat.succ_pos k
  f := fun v ρ => ![wnat w ((v 0).val - if ρ.val < (v 0).val then 1 else 0),
    bitw w (decide (ρ.val < (v 0).val))]

/-- Sampling gates for positions `base + j, …, base + j + k - 1`. -/
def sampC (w C base : ℕ) : (k j : ℕ) → base + j + k ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => sampGate w C (base + j) k (by omega) :: sampC w C base k (j + 1) (by omega)

/-- The bits produced by the sampling gates, with initial counter `r`. -/
def samp (w C base : ℕ) : (k j : ℕ) → (h : base + j + k ≤ C) → (sampC w C base k j h).Tape →
    ℕ → Fin k → Bool
  | 0, _, _, _, _ => Fin.elim0
  | k + 1, j, h, t, r =>
      Fin.cons (decide (t.1.val < r))
        (samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r))

theorem sampC_cost (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [sampC, cost_cons, sampC_cost w C base k (j + 1)]
      simp only [sampGate]; ring

theorem sampC_arity (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxArity_cons (by simp [sampGate]) (sampC_arity w C base k (j + 1) _)

theorem sampC_sample (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxSample k
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxSample_cons (by simp [sampGate])
      (fun g hg => (sampC_sample w C base k (j + 1) _ g hg).trans (Nat.le_succ k))

theorem cnt_samp (w C base : ℕ) : ∀ k j h t r, r ≤ k → cnt (samp w C base k j h t r) = r
  | 0, _, _, _, r, hr => by
      have : r = 0 := by omega
      subst this; unfold cnt; simp
  | k + 1, j, h, t, r, hr => by
      rw [samp, cnt_cons]
      by_cases hρ : t.1.val < r
      · simp only [hρ, decide_true, if_true]
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega
      · simp only [hρ, decide_false, if_false, Bool.false_eq_true]
        have : t.1.val < k + 1 := t.1.isLt
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega

theorem card_fin_lt (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ρ.val < r).card = r := by
  have : (univ.filter fun ρ : Fin k => ρ.val < r) = (univ : Finset (Fin r)).map
      (Fin.castLEEmb hr) := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨ρ.val, h⟩, rfl⟩
    · rintro ⟨i, rfl⟩; simp
  rw [this, card_map, card_univ, Fintype.card_fin]

theorem card_fin_ge (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ¬ ρ.val < r).card = k - r := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun ρ : Fin k => ρ.val < r)
  rw [card_fin_lt k r hr, card_univ, Fintype.card_fin] at h
  omega

/-- Card of a filter on a product, as a sum over the first coordinate. -/
theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop)
    [DecidablePred P] :
    (univ.filter P).card = ∑ a, (univ.filter fun b => P (a, b)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
  refine sum_congr rfl fun a _ => ?_
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; rw [← hq.2]; exact hq.1
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [hb], rfl⟩

theorem card_samp (w C base : ℕ) : ∀ k j h r (B : Fin k → Bool), cnt B = r →
    (univ.filter fun t => samp w C base k j h t r = B).card = r.factorial * (k - r).factorial
  | 0, j, h, r, B, hB => by
      have : r = 0 := by have := cnt_le B; omega
      subst this
      simp only [Nat.factorial_zero, Nat.sub_zero, mul_one]
      have hall : ∀ t, samp w C base 0 j h t 0 = B := fun t => funext fun i => i.elim0
      rw [Finset.filter_true_of_mem (fun t _ => hall t)]
      rfl
  | k + 1, j, h, r, B, hB => by
      classical
      have key : ∀ t : (sampC w C base (k + 1) j h).Tape,
          (samp w C base (k + 1) j h t r = B ↔
            decide (t.1.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
                Fin.tail B) := by
        intro t
        rw [samp]
        constructor
        · intro e; rw [← e]; exact ⟨rfl, rfl⟩
        · rintro ⟨e1, e2⟩; rw [e1, e2]; exact Fin.cons_self_tail B
      simp_rw [key]
      refine Eq.trans (card_filter_prod (α := Fin (k + 1))
        (β := (sampC w C base k (j + 1) (by omega)).Tape) (fun t =>
        decide (t.1.val < r) = B 0 ∧
          samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
            Fin.tail B)) ?_
      have hBt := cnt_tail B
      by_cases hb : B 0 = true
      · rw [if_pos hb] at hBt
        have hr : r ≤ k + 1 := by have := cnt_le B; omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ρ.val < r then (r - 1).factorial * (k - (r - 1)).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp only [hρ, decide_true, hb, true_and, if_true]
            exact card_samp w C base k (j + 1) _ (r - 1) (Fin.tail B) (by omega)
          · simp [hρ, hb]
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_lt _ _ hr, smul_eq_mul]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [Nat.factorial_succ, show k + 1 - (r' + 1) = k - r' by omega]
        ring
      · have hb' : B 0 = false := by simpa using hb
        rw [if_neg hb] at hBt
        have hr : r ≤ k := by have := cnt_le (Fin.tail B); omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ¬ ρ.val < r then r.factorial * (k - r).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp [hρ, hb']
          · simp only [hρ, decide_false, hb', true_and, if_false, not_false_eq_true, if_true]
            exact card_samp w C base k (j + 1) _ r (Fin.tail B) (by omega)
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_ge _ _ (by omega), smul_eq_mul]
        rw [show k + 1 - r = (k - r) + 1 by omega, Nat.factorial_succ]
        ring

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Mem =====
section

/-! Memory semantics of the sampling and counting circuits. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem sampGate_apply_C (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ C =
      wnat w ((mem C).val - if ρ.val < (mem C).val then 1 else 0) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨0, by simp [sampGate]⟩

theorem sampGate_apply_a (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ a = bitw w (decide (ρ.val < (mem C).val)) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨1, by simp [sampGate]⟩

theorem sampGate_apply_other (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m)
    (b : ℕ) (hb1 : b ≠ C) (hb2 : b ≠ a) : (sampGate w C a k h).apply mem ρ b = mem b := by
  apply Gate.apply_of_not_mem
  intro i
  fin_cases i <;> simp [sampGate] <;> omega

theorem run_sampC_frame (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (a : ℕ), a ≠ C →
    (a < base + j ∨ base + j + k ≤ a) → Circuit.run (sampC w C base k j h) t mem a = mem a
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, j, h, t, mem, a, haC, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) a = _
      rw [run_sampC_frame w C base k (j + 1) _ t _ a haC (by omega)]
      exact sampGate_apply_other w C (base + j) k _ mem ρ a haC (by omega)

theorem run_sampC_bits (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (r : ℕ), r < 2 ^ w →
    mem C = wnat w r → ∀ i : Fin k,
      Circuit.run (sampC w C base k j h) t mem (base + j + i) = bitw w (samp w C base k j h t r i)
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | k + 1, j, h, t, mem, r, hr, hC, i => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) (base + j + i) =
          bitw w ((Fin.cons (decide (ρ.val < r))
            (samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r)) :
              Fin (k + 1) → Bool) i)
      have hCv : (mem C).val = r := by rw [hC]; exact wnat_val hr
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [run_sampC_frame w C base k (j + 1) _ t _ _ (by simp; omega) (by simp)]
        simp only [Fin.val_zero, add_zero, Fin.cons_zero]
        rw [sampGate_apply_a, hCv]
      · have hm : (sampGate w C (base + j) k (by omega)).apply mem ρ C =
            wnat w (if ρ.val < r then r - 1 else r) := by
          rw [sampGate_apply_C, hCv]
          split_ifs <;> rfl
        have := run_sampC_bits w C base k (j + 1) (by omega) t _
          (if ρ.val < r then r - 1 else r) (by split_ifs <;> omega) hm i'
        simp only [Fin.val_succ, Fin.cons_succ]
        rw [show base + j + (i'.val + 1) = base + (j + 1) + i'.val by omega, this]

/-! ## Counting gates -/

/-- Add `mark (header of record i)` to the counter in cell `C`. -/
def cntGate (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C) : Gate (Word w) where
  k := 2
  addr := ![s * i, C]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, wnat w ((v 1).val + if mark (v 0) then 1 else 0)]

theorem cntGate_apply_C (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C)
    (mem : ℕ → Word w) (ρ : Fin (cntGate w s C i mark h).m) :
    (cntGate w s C i mark h).apply mem ρ C =
      wnat w ((mem C).val + if mark (mem (s * i)) then 1 else 0) :=
  Gate.apply_addr (cntGate w s C i mark h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)

theorem lt_of_mul {s j k C : ℕ} (hs : 0 < s) (h : s * (j + (k + 1)) ≤ C) : s * j < C := by
  have : s * j < s * (j + (k + 1)) := Nat.mul_lt_mul_of_pos_left (by omega) hs
  omega

theorem mul_mono' {s j k C : ℕ} (h : s * (j + (k + 1)) ≤ C) : s * (j + 1 + k) ≤ C := by
  rwa [show j + 1 + k = j + (k + 1) by omega]

/-- Counting gates for records `j, …, j + k - 1`. -/
def cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (k j : ℕ) → s * (j + k) ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => cntGate w s C j mark (lt_of_mul hs h).ne ::
      cntC w s C mark hs k (j + 1) (mul_mono' h)

theorem cntC_cost (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [cntC, cost_cons, cntC_cost w s C mark hs k (j + 1)]
      simp only [cntGate]; ring

theorem cntC_arity (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => maxArity_cons (by simp [cntGate]) (cntC_arity w s C mark hs k (j + 1) _)

theorem cntC_det (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).Deterministic
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => by
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · rfl
      · exact cntC_det w s C mark hs k (j + 1) _ g hg

theorem run_cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ (k j : ℕ) (h : s * (j + k) ≤ C) (t : (cntC w s C mark hs k j h).Tape)
    (mem : ℕ → Word w), (mem C).val + k < 2 ^ w → ∀ a,
      Circuit.run (cntC w s C mark hs k j h) t mem a =
        if a = C then
          wnat w ((mem C).val + ∑ i : Fin k, if mark (mem (s * (j + i))) then 1 else 0)
        else mem a
  | 0, j, h, t, mem, hk, a => by
      show mem a = _
      split_ifs with ha
      · subst ha; simp only [univ_eq_empty, sum_empty, add_zero]
        exact (Fin.ext (wnat_val (by omega))).symm
      · rfl
  | k + 1, j, h, t, mem, hk, a => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cntC w s C mark hs k (j + 1) _) t
        ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ) a = _
      have hjC : s * j < C := lt_of_mul hs h
      have hother : ∀ b, b ≠ C →
          (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ b = mem b := by
        intro b hb
        by_cases hbj : b = s * j
        · subst hbj
          exact Gate.apply_addr (cntGate w s C j mark (lt_of_mul hs h).ne) mem ρ
            (⟨0, Nat.two_pos⟩ : Fin 2)
        · apply Gate.apply_of_not_mem
          intro i; fin_cases i <;> simp [cntGate] <;> omega
      have hgC : (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C =
          wnat w ((mem C).val + if mark (mem (s * j)) then 1 else 0) :=
        cntGate_apply_C w s C j mark _ mem ρ
      have hgCv : ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C).val =
          (mem C).val + if mark (mem (s * j)) then 1 else 0 := by
        rw [hgC]; apply wnat_val; split_ifs <;> omega
      rw [run_cntC w s C mark hs k (j + 1) _ t _ (by rw [hgCv]; split_ifs <;> omega) a]
      split_ifs with ha
      · rw [hgCv, Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ]
        have : ∀ i : Fin k, (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ
            (s * (j + 1 + i)) = mem (s * (j + (i + 1))) := by
          intro i
          rw [hother _ ?_, show j + 1 + i.val = j + (i.val + 1) by omega]
          have : s * (j + 1 + i) < s * (j + (k + 1)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hs
          omega
        simp only [this]
        congr 1
        ring
      · exact hother a ha

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Lib2 =====
section

/-! Generic lemmas: uprob under equivalences, tapes, zero gate, stabilizer decomposition. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem uprob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    uprob (fun ω => E (e ω)) = uprob E := by
  classical
  rw [uprob_eq, uprob_eq, Fintype.card_congr e]
  congr 2
  refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

theorem uprob_prod_irrel {Ω Q : Type*} [Fintype Ω] [Fintype Q] [Nonempty Q] (E : Ω → Prop) :
    uprob (fun q : Ω × Q => E q.1) = uprob E := by
  classical
  rw [uprob_eq, uprob_eq]
  have : (univ.filter fun q : Ω × Q => E q.1) = (univ.filter E) ×ˢ (univ : Finset Q) := by
    ext q; simp
  rw [this, card_product, Fintype.card_prod, card_univ]
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [mul_div_mul_right _ _ hQ.ne']

instance tape_nonempty {W : Type} : (c : Circuit W) → Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => by
      haveI := tape_nonempty c
      haveI : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
      exact inferInstanceAs (Nonempty (Fin g.m × Circuit.Tape c))

theorem card_filter_equiv_fst {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : X → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).1).card = (univ.filter P).card * Fintype.card Y := by
  rw [← card_univ (α := Y), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

theorem card_filter_equiv_snd {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : Y → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).2).card = Fintype.card X * (univ.filter P).card := by
  rw [← card_univ (α := X), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩

/-! ## Zero gate -/

/-- Set cell `C` to `0`. -/
def zeroGate (w C : ℕ) : Gate (Word w) where
  k := 1
  addr := ![C]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![Word.zero w]

theorem zeroGate_apply (w C : ℕ) (mem : ℕ → Word w) (ρ : Fin (zeroGate w C).m) (a : ℕ) :
    (zeroGate w C).apply mem ρ a = if a = C then Word.zero w else mem a := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (zeroGate w C) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [zeroGate]; exact Ne.symm h

/-! ## Stabilizer of a marking: decomposition into two pointwise stabilizers -/

section Stab

variable {n : ℕ} (m : Fin n → Bool)

/-- Permutations fixing every unmarked point. -/
abbrev FixF := {π : Equiv.Perm (Fin n) // ∀ i, m i = false → π i = i}
/-- Permutations fixing every marked point. -/
abbrev FixH := {π : Equiv.Perm (Fin n) // ∀ i, m i = true → π i = i}

theorem fixF_pres (π : FixF m) : m ∘ π.1 = m := by
  funext i
  simp only [Function.comp]
  by_cases hi : m i = false
  · rw [π.2 i hi]
  · have hπi : m (π.1 i) = true := by
      by_contra h
      have h' : m (π.1 i) = false := by simpa using h
      have e := π.1.injective (π.2 _ h')
      rw [e] at h'; exact hi h'
    rw [hπi]; simpa using hi

theorem fixH_pres (π : FixH m) : m ∘ π.1 = m := by
  funext i
  simp only [Function.comp]
  by_cases hi : m i = true
  · rw [π.2 i hi]
  · have hπi : m (π.1 i) = false := by
      by_contra h
      have h' : m (π.1 i) = true := by simpa using h
      have e := π.1.injective (π.2 _ h')
      rw [e] at h'; exact hi h'
    rw [hπi]; simpa using hi

/-- `(π, δ) ↦ π * δ`. -/
def stabMul (p : FixF m × FixH m) : Equiv.Perm (Fin n) := p.1.1 * p.2.1

theorem stabMul_pres (p : FixF m × FixH m) : m ∘ stabMul m p = m := by
  unfold stabMul
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, fixF_pres, fixH_pres]

theorem stabMul_inj : Function.Injective (stabMul m) := by
  rintro ⟨π, δ⟩ ⟨π', δ'⟩ h
  simp only [stabMul] at h
  have hd : ∀ i, m i = false → δ.1 i = δ'.1 i := by
    intro i hi
    have e := congrArg (fun f : Equiv.Perm (Fin n) => f i) h
    simp only [Equiv.Perm.mul_apply] at e
    have h1 : m (δ.1 i) = false := by rw [← hi]; exact congrFun (fixH_pres m δ) i
    have h2 : m (δ'.1 i) = false := by rw [← hi]; exact congrFun (fixH_pres m δ') i
    rwa [π.2 _ h1, π'.2 _ h2] at e
  have hdd : δ = δ' := by
    apply Subtype.ext; ext i
    cases hi : m i
    · rw [hd i hi]
    · rw [δ.2 i hi, δ'.2 i hi]
  subst hdd
  have : π.1 = π'.1 := mul_right_cancel h
  rw [Subtype.ext this]

theorem stabMul_surj (ρ : Equiv.Perm (Fin n)) (hρ : m ∘ ρ = m) : ∃ p, stabMul m p = ρ := by
  have hρ' : ∀ i, m (ρ i) = m i := fun i => congrFun hρ i
  have h1 : ∀ x, (m (ρ x) = true) ↔ (m x = true) := fun x => by rw [hρ']
  have h2 : ∀ x, (m (ρ x) = false) ↔ (m x = false) := fun x => by rw [hρ']
  let π : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (ρ.subtypePerm (p := fun x => m x = true) h1)
  let δ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (ρ.subtypePerm (p := fun x => m x = false) h2)
  have hπ : ∀ i, m i = false → π i = i := fun i hi =>
    Equiv.Perm.ofSubtype_subtypePerm_of_not_mem h1 (by simp [hi])
  have hδ : ∀ i, m i = true → δ i = i := fun i hi =>
    Equiv.Perm.ofSubtype_subtypePerm_of_not_mem h2 (by simp [hi])
  refine ⟨(⟨π, hπ⟩, ⟨δ, hδ⟩), ?_⟩
  ext i
  simp only [stabMul, Equiv.Perm.mul_apply]
  cases hi : m i
  · have hdi : δ i = ρ i := Equiv.Perm.ofSubtype_subtypePerm_of_mem h2 hi
    rw [hdi, hπ _ (by rw [hρ']; exact hi)]
  · rw [hδ i hi]
    exact congrArg _ (Equiv.Perm.ofSubtype_subtypePerm_of_mem h1 hi)

end Stab

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Copy =====
section

/-! Copy and set circuits (in-place relayout of record arrays). -/

namespace OptShuffleAux

open OblivCircuit Finset

variable {W : Type}

/-- A copy instruction: source and distinct destination. -/
abbrev CP := {p : ℕ × ℕ // p.1 ≠ p.2}

/-- Copy cell `a` into cell `b ≠ a`. -/
def copyGate (a b : ℕ) (h : a ≠ b) : Gate W where
  k := 2
  addr := ![a, b]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, v 0]

theorem copyGate_apply (a b : ℕ) (h : a ≠ b) (mem : ℕ → W) (ρ : Fin (copyGate a b h : Gate W).m)
    (c : ℕ) : (copyGate a b h : Gate W).apply mem ρ c = if c = b then mem a else mem c := by
  split_ifs with hc
  · rw [hc]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)
  · by_cases hca : c = a
    · rw [hca]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨0, Nat.two_pos⟩ : Fin 2)
    · apply Gate.apply_of_not_mem
      intro i; fin_cases i <;> simp [copyGate] <;> omega

/-- A list of copies, executed in order. -/
def copyC (ps : List CP) : Circuit W := ps.map fun p => copyGate p.1.1 p.1.2 p.2

theorem copyC_cost (ps : List CP) : (copyC ps : Circuit W).cost = 2 * ps.length := by
  induction ps with
  | nil => simp [copyC, cost_nil]
  | cons p ps ih =>
      simp only [copyC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]
      simp [copyGate]; ring

theorem copyC_arity (ps : List CP) : (copyC ps : Circuit W).MaxArity 2 := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [copyGate]

theorem copyC_det (ps : List CP) : (copyC ps : Circuit W).Deterministic := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl

/-- Safety: a later copy never reads or rewrites a cell written by an earlier one. -/
def Safe (ps : List CP) : Prop := ps.Pairwise fun p q => p.1.2 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1

theorem run_copyC_other : ∀ (ps : List CP) (t : (copyC ps : Circuit W).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1.2 ≠ a) → Circuit.run (copyC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate p.1.1 p.1.2 p.2 : Gate W).apply mem ρ) a = _
      rw [run_copyC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), copyGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]

theorem run_copyC_dst : ∀ (ps : List CP), Safe ps → ∀ (t : (copyC ps : Circuit W).Tape)
    (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (copyC ps) t mem p.1.2 = mem p.1.1
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hsafe, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate q.1.1 q.1.2 q.2 : Gate W).apply mem ρ) p.1.2 = _
      rw [Safe, List.pairwise_cons] at hsafe
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_copyC_other ps t _ _ (fun r hr => Ne.symm (hsafe.1 r hr).1), copyGate_apply, if_pos rfl]
      · rw [run_copyC_dst ps hsafe.2 t _ p hp, copyGate_apply,
          if_neg (Ne.symm (hsafe.1 p hp).2)]

/-! ## Setting cells to constants -/

/-- Set cell `a` to `v`. -/
def setGate (a : ℕ) (v : W) : Gate W where
  k := 1
  addr := ![a]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![v]

theorem setGate_apply (a : ℕ) (v : W) (mem : ℕ → W) (ρ : Fin (setGate a v).m) (c : ℕ) :
    (setGate a v).apply mem ρ c = if c = a then v else mem c := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (setGate a v) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [setGate]; exact Ne.symm h

/-- A list of constant writes. -/
def setC (ps : List (ℕ × W)) : Circuit W := ps.map fun p => setGate p.1 p.2

theorem setC_cost (ps : List (ℕ × W)) : (setC ps).cost = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [setC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]; simp [setGate]; ring

theorem setC_arity (ps : List (ℕ × W)) : (setC ps).MaxArity 1 := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [setGate]

theorem setC_det (ps : List (ℕ × W)) : (setC ps).Deterministic := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl

theorem run_setC_other : ∀ (ps : List (ℕ × W)) (t : (setC ps).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1 ≠ a) → Circuit.run (setC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate p.1 p.2).apply mem ρ) a = _
      rw [run_setC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), setGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]

theorem run_setC_mem : ∀ (ps : List (ℕ × W)), ps.Pairwise (fun p q => p.1 ≠ q.1) →
    ∀ (t : (setC ps).Tape) (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (setC ps) t mem p.1 = p.2
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hd, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate q.1 q.2).apply mem ρ) p.1 = _
      rw [List.pairwise_cons] at hd
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_setC_other ps t _ _ (fun r hr => Ne.symm (hd.1 r hr)), setGate_apply, if_pos rfl]
      · exact run_setC_mem ps hd.2 t _ p hp

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Shift =====
section

/-! Address shifting (relocation) and frame lemmas. -/

namespace OptShuffleAux

open OblivCircuit Finset

variable {W : Type}

/-- The gate `g` with every address increased by `d`. -/
def shiftGate (g : Gate W) (d : ℕ) : Gate W where
  k := g.k
  addr := fun i => g.addr i + d
  addr_inj := fun i j h => g.addr_inj (by simpa using h)
  m := g.m
  m_pos := g.m_pos
  f := g.f

/-- The circuit `c` relocated by `d`. -/
def shiftC (c : Circuit W) (d : ℕ) : Circuit W := c.map fun g => shiftGate g d

/-- Tapes of a relocated circuit. -/
def tapeShift (d : ℕ) : (c : Circuit W) → Circuit.Tape (shiftC c d) ≃ c.Tape
  | [] => Equiv.refl _
  | g :: c => (Equiv.refl (Fin g.m)).prodCongr (tapeShift d c)

theorem shiftC_cost (c : Circuit W) (d : ℕ) : (shiftC c d).cost = c.cost := by
  simp [shiftC, Circuit.cost, Function.comp_def, shiftGate]

theorem shiftC_arity {c : Circuit W} {K : ℕ} (h : c.MaxArity K) (d : ℕ) :
    (shiftC c d).MaxArity K := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'

theorem shiftC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (d : ℕ) :
    (shiftC c d).MaxSample M := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'

theorem shiftC_det {c : Circuit W} (h : c.Deterministic) (d : ℕ) :
    (shiftC c d).Deterministic := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'

theorem shiftGate_apply_low (g : Gate W) (d : ℕ) (mem : ℕ → W) (ρ : Fin (shiftGate g d).m)
    (a : ℕ) (ha : a < d) : (shiftGate g d).apply mem ρ a = mem a := by
  apply Gate.apply_of_not_mem
  intro i; simp only [shiftGate]; omega

theorem shiftGate_apply_high (g : Gate W) (d : ℕ) (mem : ℕ → W) (ρ : Fin (shiftGate g d).m)
    (b : ℕ) : (shiftGate g d).apply mem ρ (b + d) = g.apply (fun b => mem (b + d)) ρ b := by
  by_cases h : ∃ i, g.addr i = b
  · obtain ⟨i, rfl⟩ := h
    have e1 := Gate.apply_addr (shiftGate g d) mem ρ i
    have e2 := Gate.apply_addr g (fun b => mem (b + d)) ρ i
    exact e1.trans e2.symm
  · rw [Gate.apply_of_not_mem g _ ρ b (fun i hi => h ⟨i, hi⟩)]
    apply Gate.apply_of_not_mem
    intro i hi
    exact h ⟨i, by simpa [shiftGate] using hi⟩

theorem run_shiftC_low (d : ℕ) : ∀ (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W)
    (a : ℕ), a < d → Circuit.run (shiftC c d) t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (shiftC c d) t ((shiftGate g d).apply mem ρ) a = _
      rw [run_shiftC_low d c t _ a ha, shiftGate_apply_low g d mem ρ a ha]

theorem run_shiftC_high (d : ℕ) : ∀ (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W),
    (fun b => Circuit.run (shiftC c d) t mem (b + d)) =
      Circuit.run c (tapeShift d c t) (fun b => mem (b + d))
  | [], _, _ => rfl
  | g :: c, t, mem => by
      obtain ⟨ρ, t⟩ := t
      show (fun b => Circuit.run (shiftC c d) t ((shiftGate g d).apply mem ρ) (b + d)) =
        Circuit.run c (tapeShift d c t) (g.apply (fun b => mem (b + d)) ρ)
      rw [run_shiftC_high d c t]
      congr 1
      funext b
      exact shiftGate_apply_high g d mem ρ b

/-- An upper bound on every address a circuit touches. -/
def bnd (c : Circuit W) : ℕ := (c.map fun g => ∑ i, (g.addr i + 1)).sum

theorem run_frame : ∀ (c : Circuit W) (t : c.Tape) (mem : ℕ → W) (a : ℕ), bnd c ≤ a →
    Circuit.run c t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run c t (g.apply mem ρ) a = _
      have hb : bnd (g :: c) = (∑ i, (g.addr i + 1)) + bnd c := by simp [bnd]
      rw [run_frame c t _ a (by omega)]
      apply Gate.apply_of_not_mem
      intro i hi
      have : g.addr i + 1 ≤ ∑ j, (g.addr j + 1) :=
        Finset.single_le_sum (f := fun j => g.addr j + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega

theorem run_shiftC_frame (d : ℕ) (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W)
    (a : ℕ) (ha : d + bnd c ≤ a) : Circuit.run (shiftC c d) t mem a = mem a := by
  have := congrFun (run_shiftC_high d c t mem) (a - d)
  rw [show a - d + d = a by omega] at this
  rw [this, run_frame c _ _ _ (by omega), show a - d + d = a by omega]

end OptShuffleAux

end


-- ===== Solutions.OblivRAMLib.CExtCore =====
section

/-! # OblivRAMLib.CExtCore — combinatorics of the sort-based Extract

Keys are natural numbers. Before the first sort, every bucket `i < n` holds one placeholder key
`2i+1` and at most one real key `2i`; the remaining keys are `≤ 2n`. After sorting (`y`), each
placeholder directly preceded by the real key of its bucket is overwritten by `2n` (`markF`).
After a second sort (`u`), position `r < n` holds the key of bucket `r`: `2r` if the bucket has
a real element, `2r+1` otherwise. -/

namespace OblivRAMLib.CExt

/-- `y` on `[0,N)` is a rearrangement of `x` on `[0,N)`. -/
def PermOn (N : ℕ) (x y : ℕ → ℕ) : Prop := ∃ σ : Equiv.Perm (Fin N), ∀ r : Fin N, y r = x (σ r)

def Ex (N : ℕ) (P : ℕ → Prop) (x : ℕ → ℕ) : Prop := ∃ r < N, P (x r)

def AtMost (N : ℕ) (P : ℕ → Prop) (x : ℕ → ℕ) : Prop :=
  ∀ r r', r < N → r' < N → P (x r) → P (x r') → r = r'

theorem PermOn.ex_iff {N : ℕ} {x y : ℕ → ℕ} (h : PermOn N x y) (P : ℕ → Prop) :
    Ex N P x ↔ Ex N P y := by
  obtain ⟨σ, hσ⟩ := h
  constructor
  · rintro ⟨r, hr, hP⟩
    refine ⟨(σ.symm ⟨r, hr⟩ : Fin N), (σ.symm ⟨r, hr⟩).2, ?_⟩
    rw [hσ, Equiv.apply_symm_apply]; exact hP
  · rintro ⟨r, hr, hP⟩
    refine ⟨(σ ⟨r, hr⟩ : Fin N), (σ ⟨r, hr⟩).2, ?_⟩
    have := hσ ⟨r, hr⟩; simp only at this; rw [← this]; exact hP

theorem PermOn.atMost {N : ℕ} {x y : ℕ → ℕ} (h : PermOn N x y) {P : ℕ → Prop}
    (hx : AtMost N P x) : AtMost N P y := by
  obtain ⟨σ, hσ⟩ := h
  intro r r' hr hr' h1 h2
  have e1 := hσ ⟨r, hr⟩; have e2 := hσ ⟨r', hr'⟩
  simp only at e1 e2
  rw [e1] at h1; rw [e2] at h2
  have := hx _ _ (σ ⟨r, hr⟩).2 (σ ⟨r', hr'⟩).2 h1 h2
  have := σ.injective (Fin.ext this)
  simpa using congrArg Fin.val this

theorem PermOn.all {N : ℕ} {x y : ℕ → ℕ} (h : PermOn N x y) {P : ℕ → Prop}
    (hx : ∀ r < N, P (x r)) : ∀ r < N, P (y r) := by
  obtain ⟨σ, hσ⟩ := h
  intro r hr
  have := hσ ⟨r, hr⟩; simp only at this; rw [this]; exact hx _ (σ ⟨r, hr⟩).2

/-- The mark step: a placeholder preceded by the real key of its bucket becomes `2n`. -/
def markF (n : ℕ) (y : ℕ → ℕ) (r : ℕ) : ℕ :=
  if 0 < r ∧ y (r - 1) % 2 = 0 ∧ y (r - 1) < 2 * n ∧ y r = y (r - 1) + 1 then 2 * n else y r

/-- A downward-closed subset of `range N` of size `b` is `range b`. -/
theorem downset_eq (S : Finset ℕ) (hdc : ∀ a x, a ≤ x → x ∈ S → a ∈ S) :
    S = Finset.range S.card := by
  have hsub : S ⊆ Finset.range S.card := by
    intro x hx
    have : Finset.range (x + 1) ⊆ S := fun a ha =>
      hdc a x (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) hx
    have := Finset.card_le_card this
    simp at this; simp; omega
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

theorem bucket (N n : ℕ) (hnN : n ≤ N) (g : ℕ → ℕ)
    (hm : ∀ a b, a ≤ b → b < N → g a ≤ g b)
    (hU : ∀ i < n, Ex N (· = i) g ∧ AtMost N (· = i) g) : ∀ r < n, g r = r := by
  classical
  let F : ℕ → Finset ℕ := fun b => (Finset.range N).filter (fun r => g r < b)
  have hcard : ∀ b ≤ n, (F b).card = b := by
    intro b
    induction b with
    | zero => intro _; simp [F]
    | succ b ih =>
      intro hb
      have hsplit : F (b + 1) = F b ∪ (Finset.range N).filter (fun r => g r = b) := by
        ext r; simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
      have hdisj : Disjoint (F b) ((Finset.range N).filter (fun r => g r = b)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [F, Finset.mem_filter] at h1 h2; omega
      have h1 : ((Finset.range N).filter (fun r => g r = b)).card = 1 := by
        rw [Finset.card_eq_one]
        obtain ⟨⟨r, hr, hgr⟩, hat⟩ := hU b (by omega)
        refine ⟨r, ?_⟩
        ext r'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact hat r' r h1 hr h2 hgr
        · rintro rfl; exact ⟨hr, hgr⟩
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih (by omega), h1]
  have hF : ∀ b ≤ n, F b = Finset.range b := by
    intro b hb
    have := downset_eq (F b) (by
      intro a x hax hx
      simp only [F, Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨by omega, lt_of_le_of_lt (hm a x hax hx.1) hx.2⟩)
    rw [this, hcard b hb]
  intro r hr
  have h1 : r ∈ F (r + 1) := by rw [hF (r + 1) (by omega)]; simp
  have h2 : r ∉ F r := by rw [hF r (by omega)]; simp
  simp only [F, Finset.mem_filter, Finset.mem_range] at h1 h2
  omega

theorem core (N n : ℕ) (hnN : n ≤ N) (x y u : ℕ → ℕ) (S : ℕ → Prop)
    (hA : ∀ i < n, Ex N (· = 2 * i + 1) x ∧ AtMost N (· = 2 * i + 1) x)
    (hB : ∀ i < n, (Ex N (· = 2 * i) x ↔ S i) ∧ AtMost N (· = 2 * i) x)
    (hC : ∀ r < N, x r ≤ 2 * n)
    (hy : PermOn N x y) (hym : ∀ a b, a ≤ b → b < N → y a ≤ y b)
    (hu : PermOn N (markF n y) u) (hum : ∀ a b, a ≤ b → b < N → u a ≤ u b) :
    ∀ r < n, (u r = 2 * r ∧ S r) ∨ (u r = 2 * r + 1 ∧ ¬ S r) := by
  -- transfer to `y`
  have hA' : ∀ i < n, Ex N (· = 2 * i + 1) y ∧ AtMost N (· = 2 * i + 1) y := fun i hi =>
    ⟨(hy.ex_iff _).1 (hA i hi).1, hy.atMost (hA i hi).2⟩
  have hB' : ∀ i < n, (Ex N (· = 2 * i) y ↔ S i) ∧ AtMost N (· = 2 * i) y := fun i hi =>
    ⟨(hy.ex_iff _).symm.trans (hB i hi).1, hy.atMost (hB i hi).2⟩
  have _hC' : ∀ r < N, y r ≤ 2 * n := hy.all (P := fun v => v ≤ 2 * n) hC
  set z := markF n y with hzdef
  have hz2 : ∀ r, z r ≠ y r → z r = 2 * n := by
    intro r h; simp only [hzdef, markF] at h ⊢; split_ifs at h ⊢ <;> simp_all
  have hzeven : ∀ r, y r % 2 = 0 → z r = y r := by
    intro r h; simp only [hzdef, markF]; split_ifs with hc
    · omega
    · rfl
  -- no real key precedes an unmarked placeholder of its bucket
  have L : ∀ i < n, ∀ a b, a < N → b < N → y a = 2 * i → y b = 2 * i + 1 → z b = y b → False := by
    intro i hi a b ha hb hya hyb hzb
    have hab : a < b := by
      by_contra h; have := hym b a (by omega) ha; omega
    have hq1 : y a ≤ y (b - 1) := hym a (b - 1) (by omega) (by omega)
    have hq2 : y (b - 1) ≤ y b := hym (b - 1) b (by omega) hb
    have hq3 : y (b - 1) ≠ 2 * i + 1 := by
      intro h; have := (hA' i hi).2 (b - 1) b (by omega) hb h hyb; omega
    have hq : y (b - 1) = 2 * i := by omega
    have : z b = 2 * n := by
      simp only [hzdef, markF]; rw [if_pos ⟨by omega, by omega, by omega, by omega⟩]
    omega
  have hz3 : ∀ i < n, Ex N (· = i) (fun r => z r / 2) ∧ AtMost N (· = i) (fun r => z r / 2) := by
    intro i hi
    constructor
    · by_cases hS : S i
      · obtain ⟨q, hq, hyq⟩ := (hB' i hi).1.2 hS
        refine ⟨q, hq, ?_⟩; simp only at hyq ⊢
        rw [hzeven q (by omega), hyq]; omega
      · obtain ⟨q, hq, hyq⟩ := (hA' i hi).1
        try simp only at hyq
        refine ⟨q, hq, ?_⟩; try simp only
        have : z q = y q := by
          simp only [hzdef, markF]; split_ifs with hc
          · exfalso; apply hS; refine (hB' i hi).1.1 ⟨q - 1, by omega, ?_⟩; simp only; omega
          · rfl
        rw [this, hyq]; omega
    · intro r r' hr hr' h1 h2
      simp only at h1 h2
      have e1 : z r = y r := by
        by_contra h; have := hz2 r h; omega
      have e2 : z r' = y r' := by
        by_contra h; have := hz2 r' h; omega
      have c1 : y r = 2 * i ∨ y r = 2 * i + 1 := by omega
      have c2 : y r' = 2 * i ∨ y r' = 2 * i + 1 := by omega
      rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
      · exact (hB' i hi).2 r r' hr hr' c1 c2
      · exact (L i hi r r' hr hr' c1 c2 e2).elim
      · exact (L i hi r' r hr' hr c2 c1 e1).elim
      · exact (hA' i hi).2 r r' hr hr' c1 c2
  -- transfer to `u`
  have hu' : PermOn N (fun r => z r / 2) (fun r => u r / 2) := by
    obtain ⟨τ, hτ⟩ := hu; exact ⟨τ, fun r => by simp only; rw [hτ r]⟩
  have hu3 : ∀ i < n, Ex N (· = i) (fun r => u r / 2) ∧ AtMost N (· = i) (fun r => u r / 2) :=
    fun i hi => ⟨(hu'.ex_iff _).1 (hz3 i hi).1, hu'.atMost (hz3 i hi).2⟩
  have hb := bucket N n hnN (fun r => u r / 2)
    (fun a b hab hb => Nat.div_le_div_right (hum a b hab hb)) hu3
  intro r hr
  have hur := hb r hr
  try simp only at hur
  have huN : r < N := by omega
  rcases (show u r = 2 * r ∨ u r = 2 * r + 1 by omega) with h | h
  · left; refine ⟨h, ?_⟩
    obtain ⟨p, hp, hzp⟩ := (hu.ex_iff (· = 2 * r)).2 ⟨r, huN, h⟩
    try simp only at hzp
    have : z p = y p := by by_contra hh; have := hz2 p hh; omega
    exact (hB' r hr).1.1 ⟨p, hp, by simp only; omega⟩
  · right; refine ⟨h, fun hS => ?_⟩
    obtain ⟨q, hq, hyq⟩ := (hB' r hr).1.2 hS
    try simp only at hyq
    have hzq : z q = 2 * r := by rw [hzeven q (by omega), hyq]
    obtain ⟨p, hp, hup⟩ := (hu.ex_iff (· = 2 * r)).1 ⟨q, hq, hzq⟩
    try simp only at hup
    have := (hu3 r hr).2 p r hp huN (by simp only; omega) (by simp only; omega)
    subst this; omega

end OblivRAMLib.CExt

end


-- ===== Solutions.OblivRAMLib.CExt =====
section

/-! # OblivRAMLib.CExt — circuit building blocks for the Cuckoo-table Extract

* `cellC g`: a one-gate circuit that sets cell `g.t` to `g.φ (old value) (values of g.src)`.
* `passC gs`: a sequence of such gates; if the targets are distinct and no target is read by
  any gate, the result is the simultaneous update (`passC_spec`).
* `sortC d N`: the AKS/Seiferas record sorter (`OptCompactLib.netC`), relocated to base `d`,
  on `N` records of `4` words keyed by word `0`. `sortC_spec` works on an arbitrary memory. -/

namespace OblivRAMLib.CExt

open OblivCircuit OptCompact OptCompactLib

section Pass

variable {W : Type} [Inhabited W]

structure CG (W : Type) where
  t : ℕ
  src : List ℕ
  φ : W → List W → W

noncomputable def cellC (g : CG W) : Circuit W :=
  opC (g.t :: g.src).dedup (List.nodup_dedup _)
    (fun mem x => if x = g.t then g.φ (mem g.t) (g.src.map mem) else mem x)

theorem runD_cellC (g : CG W) (mem : ℕ → W) :
    runD (cellC g) mem = Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)) := by
  unfold cellC; rw [runD_opC]; funext x
  have hr : ∀ a ∈ g.t :: g.src, restrictL (g.t :: g.src).dedup mem a = mem a := by
    intro a ha; unfold restrictL; rw [if_pos (List.mem_dedup.2 ha)]
  have hsrc : g.src.map (restrictL (g.t :: g.src).dedup mem) = g.src.map mem :=
    List.map_congr_left (fun a ha => hr a (List.mem_cons_of_mem _ ha))
  rw [Function.update_apply]
  by_cases hx : x = g.t
  · subst hx
    rw [if_pos (List.mem_dedup.2 (by simp)), if_pos rfl, if_pos rfl, hsrc, hr _ (by simp)]
  · rw [if_neg hx]
    split_ifs with h
    · exact hr x (List.mem_dedup.1 h)
    · rfl

theorem cost_cellC (g : CG W) : Circuit.cost (cellC g) ≤ g.src.length + 1 := by
  unfold cellC; rw [cost_opC]
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simpa using this

theorem det_cellC (g : CG W) : Circuit.Deterministic (cellC g) := det_opC _ _ _

theorem arity_cellC (g : CG W) {K : ℕ} (hK : g.src.length + 1 ≤ K) :
    Circuit.MaxArity (cellC g) K := by
  apply arity_opC
  have := (List.dedup_sublist (g.t :: g.src)).length_le
  simp at this; omega

noncomputable def passC (gs : List (CG W)) : Circuit W := seqC (gs.map cellC)

theorem runD_passC_cons (g : CG W) (gs : List (CG W)) (mem : ℕ → W) :
    runD (passC (g :: gs)) mem = runD (passC gs) (runD (cellC g) mem) := by
  simp only [passC, List.map_cons, seqC, List.flatten_cons]; rw [runD_append]

theorem passC_spec : ∀ (gs : List (CG W)), (gs.map CG.t).Nodup →
    (∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src) → ∀ mem : ℕ → W,
    (∀ a, a ∉ gs.map CG.t → runD (passC gs) mem a = mem a) ∧
    (∀ g ∈ gs, runD (passC gs) mem g.t = g.φ (mem g.t) (g.src.map mem))
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ h => by simp at h⟩
  | g :: gs, hT, hS, mem => by
    rw [List.map_cons, List.nodup_cons] at hT
    have ih := passC_spec gs hT.2 (fun a ha b hb => hS a (by simp [ha]) b (by simp [hb]))
      (Function.update mem g.t (g.φ (mem g.t) (g.src.map mem)))
    rw [runD_passC_cons, runD_cellC]
    constructor
    · intro a ha
      have ha1 : a ≠ g.t := fun e => ha (by simp [e])
      have ha2 : a ∉ gs.map CG.t := fun h => ha (List.mem_cons_of_mem _ h)
      rw [ih.1 a ha2, Function.update_apply, if_neg ha1]
    · intro h hh
      rcases List.mem_cons.1 hh with rfl | hh
      · rw [ih.1 h.t hT.1, Function.update_apply, if_pos rfl]
      · rw [ih.2 h hh]
        have hne : h.t ≠ g.t := fun e => hT.1 (e ▸ List.mem_map_of_mem hh)
        rw [Function.update_apply, if_neg hne]
        congr 1
        refine List.map_congr_left (fun a ha => ?_)
        rw [Function.update_apply, if_neg]
        intro e; subst e
        exact hS g (by simp) h (by simp [hh]) ha

theorem det_passC (gs : List (CG W)) : Circuit.Deterministic (passC gs) :=
  det_seqC _ (fun c hc => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 hc; exact det_cellC g)

theorem arity_passC (gs : List (CG W)) {K : ℕ} (hK : ∀ g ∈ gs, g.src.length + 1 ≤ K) :
    Circuit.MaxArity (passC gs) K :=
  arity_seqC _ (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact arity_cellC g (hK g hg))

theorem cost_passC (gs : List (CG W)) {B : ℕ} (hB : ∀ g ∈ gs, g.src.length + 1 ≤ B) :
    Circuit.cost (passC gs) ≤ gs.length * B := by
  have := cost_seqC_le (gs.map cellC) B (fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc; exact (cost_cellC g).trans (hB g hg))
  simpa [passC] using this

end Pass

section Shift

variable {W : Type}

theorem runD_shiftC (d : ℕ) : ∀ (c : Circuit W) (mem : ℕ → W),
    runD (OptShuffleAux.shiftC c d) mem =
      fun a => if a < d then mem a else runD c (fun b => mem (b + d)) (a - d)
  | [], mem => by
    funext a
    show mem a = if a < d then mem a else mem (a - d + d)
    split_ifs with h
    · rfl
    · rw [Nat.sub_add_cancel (by omega)]
  | g :: c, mem => by
    show runD (OptShuffleAux.shiftC c d)
      ((OptShuffleAux.shiftGate g d).apply mem ⟨0, g.m_pos⟩) = _
    rw [runD_shiftC d c]
    funext a
    split_ifs with ha
    · exact OptShuffleAux.shiftGate_apply_low g d mem ⟨0, g.m_pos⟩ a ha
    · show runD c (fun b => (OptShuffleAux.shiftGate g d).apply mem ⟨0, g.m_pos⟩ (b + d)) (a - d) =
        runD c (g.apply (fun b => mem (b + d)) ⟨0, g.m_pos⟩) (a - d)
      congr 2; funext b
      exact OptShuffleAux.shiftGate_apply_high g d mem ⟨0, g.m_pos⟩ b

theorem det_shiftC (d : ℕ) (c : Circuit W) (h : c.Deterministic) :
    (OptShuffleAux.shiftC c d).Deterministic := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'

theorem arity_shiftC (d : ℕ) (c : Circuit W) {K : ℕ} (h : c.MaxArity K) :
    (OptShuffleAux.shiftC c d).MaxArity K := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'

end Shift

section SortSec

variable {w : ℕ}

def extM {s N : ℕ} (y : Fin N → Rec w s) (R : ℕ → Rec w s) : ℕ → Rec w s :=
  fun r => if h : r < N then y ⟨r, h⟩ else R r

theorem extM_swap {s N : ℕ} (y : Fin N → Rec w s) (R : ℕ → Rec w s) (a b : Fin N) :
    extM y R ∘ Equiv.swap (a : ℕ) (b : ℕ) = extM (y ∘ Equiv.swap a b) R := by
  funext r
  simp only [Function.comp]
  by_cases ha : r = a
  · subst ha; simp [extM, Equiv.swap_apply_left]
  · by_cases hb : r = b
    · subst hb; simp [extM, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      unfold extM
      split_ifs with h
      · have ha' : (⟨r, h⟩ : Fin N) ≠ a := fun e => ha (congrArg Fin.val e ▸ rfl)
        have hb' : (⟨r, h⟩ : Fin N) ≠ b := fun e => hb (congrArg Fin.val e ▸ rfl)
        simp [Equiv.swap_apply_of_ne_of_ne ha' hb']
      · rfl

theorem runD_compC_ext {s N : ℕ} (hs : 0 < s) (key : Word w → ℕ) (c : Comparator N)
    (y : Fin N → Rec w s) (R : ℕ → Rec w s) :
    runD (compC s key c) (lay hs (extM y R)) = lay hs (extM (recAct hs key c y) R) := by
  unfold compC
  have hne : (c.i : ℕ) ≠ c.j := Nat.ne_of_lt c.h
  rw [runD_recSwapC hs _ _ hne]
  have e1 : extM y R c.i = y c.i := by simp [extM]
  have e2 : extM y R c.j = y c.j := by simp [extM]
  rw [e1, e2]
  unfold recAct header
  split_ifs with h1 h2 h2
  · rw [extM_swap]
  · simp at h1; omega
  · simp at h1; omega
  · rfl

theorem runD_netC_ext {s N : ℕ} (hs : 0 < s) (key : Word w → ℕ) (R : ℕ → Rec w s) :
    ∀ (cs : List (Comparator N)) (y : Fin N → Rec w s),
    runD (netC s key cs) (lay hs (extM y R)) =
      lay hs (extM (cs.foldl (fun y c => recAct hs key c y) y) R)
  | [], y => rfl
  | c :: cs, y => by
    unfold netC; simp only [List.map_cons, seqC, List.flatten_cons, List.foldl_cons]
    rw [runD_append, runD_compC_ext]
    exact runD_netC_ext hs key R cs _

def keyV : Word w → ℕ := fun v => v.val

/-- Record `r` (4 words) of the region at base `d`. -/
def recAt (d : ℕ) (mem : ℕ → Word w) (r : ℕ) : Rec w 4 := fun j => mem (4 * r + j + d)

noncomputable def sortC (d N : ℕ) : Circuit (Word w) :=
  OptShuffleAux.shiftC (netC 4 (keyV (w := w)) (network N).comparators) d

theorem det_sortC (d N : ℕ) : (sortC (w := w) d N).Deterministic :=
  det_shiftC d _ (det_netC _ _)

theorem arity_sortC (d N : ℕ) : (sortC (w := w) d N).MaxArity 8 :=
  arity_shiftC d _ (MaxArity.mono (arity_netC _ _) (by norm_num))

theorem cost_sortC (d N : ℕ) : (sortC (w := w) d N).cost ≤ 10 ^ 65 * 4 * N * Nat.clog 2 N := by
  unfold sortC; rw [OptShuffleAux.shiftC_cost]
  have h1 := cost_netC_le (w := w) (s := 4) keyV (network N).comparators
  have h2 := network_size_le N
  unfold ComparatorNetwork.size at h2
  calc Circuit.cost (netC 4 keyV (network N).comparators)
      ≤ (network N).comparators.length * (4 * 4) := h1
    _ ≤ 705 * 10 ^ 61 * N * Nat.clog 2 N * (4 * 4) := Nat.mul_le_mul_right _ h2
    _ ≤ 10 ^ 65 * 4 * N * Nat.clog 2 N := by
      have : 705 * 10 ^ 61 * 4 ≤ 10 ^ 65 := by norm_num
      calc 705 * 10 ^ 61 * N * Nat.clog 2 N * (4 * 4)
          = (705 * 10 ^ 61 * 4) * (4 * N * Nat.clog 2 N) := by ring
        _ ≤ 10 ^ 65 * (4 * N * Nat.clog 2 N) := Nat.mul_le_mul_right _ this
        _ = _ := by ring

theorem sortC_spec (d N : ℕ) (mem : ℕ → Word w) :
    ∃ σ : Equiv.Perm (Fin N),
      (∀ i : Fin N, recAt d (runD (sortC d N) mem) i = recAt d mem (σ i)) ∧
      (∀ a b : Fin N, a ≤ b →
        (recAt d (runD (sortC d N) mem) a 0).val ≤ (recAt d (runD (sortC d N) mem) b 0).val) ∧
      (∀ a, a < d ∨ d + 4 * N ≤ a → runD (sortC d N) mem a = mem a) := by
  have hs : 0 < 4 := by norm_num
  set R : ℕ → Rec w 4 := unlay 4 (fun b => mem (b + d)) with hRdef
  set y : Fin N → Rec w 4 := fun i => R i with hydef
  have hyR : extM y R = R := funext fun r => by unfold extM; split_ifs <;> rfl
  have hR : (fun b => mem (b + d)) = lay hs (extM y R) := by rw [hyR, lay_unlay]
  set cs := (network N).comparators
  set F := cs.foldl (fun y c => recAct hs keyV c y) y with hF
  have hrun : runD (sortC d N) mem =
      fun a => if a < d then mem a else lay hs (extM F R) (a - d) := by
    unfold sortC; rw [runD_shiftC, hR, runD_netC_ext]
  have hrec : ∀ i : Fin N, recAt d (runD (sortC d N) mem) i = F i := by
    intro i; funext j
    unfold recAt; rw [hrun]; simp only
    rw [if_neg (by omega), show 4 * (i : ℕ) + (j : ℕ) + d - d = 4 * i + j by omega, lay_apply]
    simp [extM]
  have hfold := fold_recAct_eq hs keyV cs y
  refine ⟨permOf cs (fun i => keyV (header hs (y i))), ?_, ?_, ?_⟩
  · intro i
    rw [hrec]
    exact congrFun hfold i
  · intro a b hab
    rw [hrec, hrec]
    have hk := keys_fold_recAct hs keyV cs y
    have hmono := network_sorts N ℕ (fun i => keyV (header hs (y i)))
    unfold ComparatorNetwork.exec at hmono
    have := hmono hab
    rw [← hk] at this
    exact this
  · intro a ha
    rw [hrun]; simp only
    split_ifs with h
    · rfl
    · have h4 : N ≤ (a - d) / 4 := by omega
      unfold lay extM
      rw [dif_neg (by omega)]
      rw [hRdef]; unfold unlay
      show mem (4 * ((a - d) / 4) + (a - d) % 4 + d) = mem a
      congr 1
      have := Nat.div_add_mod (a - d) 4
      omega

end SortSec

section Range

variable {W : Type} [Inhabited W]

/-- A pass `g 0, …, g (K-1)` with distinct targets, none of them read by any gate. -/
theorem pass_range (K : ℕ) (g : ℕ → CG W)
    (hinj : ∀ r r', r < K → r' < K → (g r).t = (g r').t → r = r')
    (hsrc : ∀ r r', r < K → r' < K → (g r).t ∉ (g r').src) (mem : ℕ → W) :
    (∀ r < K, runD (passC ((List.range K).map g)) mem (g r).t =
      (g r).φ (mem (g r).t) ((g r).src.map mem)) ∧
    (∀ a, (∀ r < K, (g r).t ≠ a) → runD (passC ((List.range K).map g)) mem a = mem a) := by
  have hnd : (((List.range K).map g).map CG.t).Nodup := by
    rw [List.map_map]
    refine List.Nodup.map_on ?_ (List.nodup_range)
    intro x hx y hy hxy
    exact hinj x y (List.mem_range.1 hx) (List.mem_range.1 hy) hxy
  have hS : ∀ a ∈ (List.range K).map g, ∀ b ∈ (List.range K).map g, a.t ∉ b.src := by
    intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hb
    exact hsrc r r' (List.mem_range.1 hr) (List.mem_range.1 hr')
  have h := passC_spec _ hnd hS mem
  refine ⟨fun r hr => h.2 (g r) (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩), ?_⟩
  intro a ha
  apply h.1
  intro hm
  rw [List.map_map] at hm
  obtain ⟨r, hr, e⟩ := List.mem_map.1 hm
  exact ha r (List.mem_range.1 hr) e

end Range

section Extract

variable {w : ℕ}

def wN (w m : ℕ) : Word w := OblivRAM.Word.ofNat w m

theorem wN_val {m : ℕ} (h : m < 2 ^ w) : (wN w m).val = m := Nat.mod_eq_of_lt h

/-- Key pass. Record `r < M0` (table, scratch, stash): key `2·idx` if its flag is `1`, else
`2n`. Record `M0 + i` (placeholder `i`): key `2i+1`. -/
def keyG (n d M0 r : ℕ) : CG (Word w) where
  t := 4 * r + d
  src := [4 * r + 3 + d]
  φ := fun f l => if r < M0 then
      (if f = wN w 1 then wN w (2 * (l.headD (Word.zero w)).val) else wN w (2 * n))
    else wN w (2 * (r - M0) + 1)

/-- Mark pass: word 3 of record `r+1` becomes `1` iff record `r` holds a real key `2i < 2n`
and record `r+1` the placeholder key `2i+1`. -/
def markG (n d r : ℕ) : CG (Word w) where
  t := 4 * (r + 1) + 3 + d
  src := [4 * r + d, 4 * (r + 1) + d]
  φ := fun _ l =>
    if (l.getD 0 (Word.zero w)).val % 2 = 0 ∧ (l.getD 0 (Word.zero w)).val < 2 * n ∧
        (l.getD 1 (Word.zero w)).val = (l.getD 0 (Word.zero w)).val + 1
    then wN w 1 else Word.zero w

/-- Apply pass: a marked record (`r ≥ 1`) gets key `2n`. -/
def applyG (n d r : ℕ) : CG (Word w) where
  t := 4 * (r + 1) + d
  src := [4 * (r + 1) + 3 + d]
  φ := fun v l => if l.headD (Word.zero w) = wN w 1 then wN w (2 * n) else v

/-- Output pass: cell `a = 3i + k` of the output array. -/
def outG (n d a : ℕ) : CG (Word w) where
  t := a
  src := [4 * (a / 3) + a % 3 + d]
  φ := fun _ l => if a % 3 = 0 then
      (if (l.headD (Word.zero w)).val % 2 = 0 ∧ (l.headD (Word.zero w)).val < 2 * n then wN w 1
        else Word.zero w)
    else l.headD (Word.zero w)

/-- The Extract circuit on `M0` table/stash records at base `d`, plus `n` placeholders. -/
noncomputable def extC (n d M0 : ℕ) : Circuit (Word w) :=
  passC ((List.range (M0 + n)).map (keyG n d M0)) ++ sortC d (M0 + n) ++
  passC ((List.range (M0 + n - 1)).map (markG n d)) ++
  passC ((List.range (M0 + n - 1)).map (applyG n d)) ++ sortC d (M0 + n) ++
  passC ((List.range (3 * n)).map (outG n d))

theorem det_extC (n d M0 : ℕ) : (extC (w := w) n d M0).Deterministic := by
  unfold extC
  repeat' first | apply det_append | apply det_passC | apply det_sortC

theorem arity_extC (n d M0 : ℕ) : (extC (w := w) n d M0).MaxArity 8 := by
  unfold extC
  repeat' first | apply arity_append | apply arity_sortC
  all_goals apply arity_passC; intro g hg; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg
  all_goals simp [keyG, markG, applyG, outG]

theorem cost_extC (n d M0 : ℕ) : (extC (w := w) n d M0).cost ≤
    2 * (10 ^ 65 * 4 * (M0 + n) * Nat.clog 2 (M0 + n)) + 9 * (M0 + n) + 6 * n := by
  unfold extC
  simp only [cost_append]
  have h1 := cost_passC (W := Word w) ((List.range (M0 + n)).map (keyG n d M0)) (B := 2)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [keyG])
  have h2 := cost_passC (W := Word w) ((List.range (M0 + n - 1)).map (markG n d)) (B := 3)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [markG])
  have h3 := cost_passC (W := Word w) ((List.range (M0 + n - 1)).map (applyG n d)) (B := 2)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [applyG])
  have h4 := cost_passC (W := Word w) ((List.range (3 * n)).map (outG n d)) (B := 2)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [outG])
  have h5 := cost_sortC (w := w) d (M0 + n)
  simp only [List.length_map, List.length_range] at h1 h2 h3 h4
  have : M0 + n - 1 ≤ M0 + n := Nat.sub_le _ _
  nlinarith

end Extract

section ExtractSem

variable {w : ℕ}

theorem rec0 (d : ℕ) (mem : ℕ → Word w) (r : ℕ) : recAt d mem r 0 = mem (4 * r + d) := by
  simp [recAt]

theorem recj (d : ℕ) (mem : ℕ → Word w) (r : ℕ) (j : Fin 4) :
    recAt d mem r j = mem (4 * r + j + d) := rfl

/-- Records carried through a sort: word `j` of output record `i` is word `j` of input
record `σ i`. -/
theorem sort_word {d N : ℕ} {m m' : ℕ → Word w} {σ : Equiv.Perm (Fin N)}
    (h : ∀ i : Fin N, recAt d m' i = recAt d m (σ i)) (i : Fin N) (j : ℕ) (hj : j < 4) :
    m' (4 * i + j + d) = m (4 * (σ i : ℕ) + j + d) := by
  have := congrFun (h i) ⟨j, hj⟩; simpa [recj] using this

theorem extC_spec (n d M0 : ℕ) (hw : 2 * n + 2 ≤ 2 ^ w) (hd : 3 * n ≤ d)
    (X : Fin n → OblivHT.Elem w) (mem : ℕ → Word w)
    (H1 : ∀ r, r < M0 → mem (4 * r + d) = wN w 1 →
      ∃ h : (mem (4 * r + 3 + d)).val < n,
        X ⟨_, h⟩ = some (mem (4 * r + 1 + d), mem (4 * r + 2 + d)))
    (H2 : ∀ r r', r < M0 → r' < M0 → mem (4 * r + d) = wN w 1 → mem (4 * r' + d) = wN w 1 →
      mem (4 * r + 3 + d) = mem (4 * r' + 3 + d) → r = r')
    (H3 : ∀ i : Fin n, X i ≠ none →
      ∃ r, r < M0 ∧ mem (4 * r + d) = wN w 1 ∧ (mem (4 * r + 3 + d)).val = i) :
    OblivHT.readArr n (runD (extC n d M0) mem) = X := by
  classical
  set N := M0 + n with hN
  have hpow : ∀ m, m ≤ 2 * n + 1 → (wN w m).val = m := fun m hm => wN_val (by omega)
  have hone_ne : wN w 1 ≠ Word.zero w := by
    intro h; have := congrArg Fin.val h; rw [hpow 1 (by omega)] at this
    simp [Word.zero] at this
  set m1 := runD (passC ((List.range N).map (keyG n d M0))) mem with hm1
  set m2 := runD (sortC d N) m1 with hm2
  set m3 := runD (passC ((List.range (N - 1)).map (markG (w := w) n d))) m2 with hm3
  set m4 := runD (passC ((List.range (N - 1)).map (applyG (w := w) n d))) m3 with hm4
  set m5 := runD (sortC d N) m4 with hm5
  set m6 := runD (passC ((List.range (3 * n)).map (outG (w := w) n d))) m5 with hm6
  have hrun : runD (extC n d M0) mem = m6 := by
    unfold extC; simp only [runD_append]; rfl
  rw [hrun]
  -- stage 1: keys
  obtain ⟨k1, k2⟩ := pass_range N (keyG (w := w) n d M0)
    (fun r r' _ _ h => by simp only [keyG] at h; omega)
    (fun r r' _ _ => by simp only [keyG, List.mem_singleton]; omega) mem
  simp only [keyG, List.map_cons, List.map_nil, List.headD_cons] at k1 k2
  rw [← hm1] at k1 k2
  set x : ℕ → ℕ := fun r => (m1 (4 * r + d)).val with hx
  have hx_real : ∀ r, r < M0 → mem (4 * r + d) = wN w 1 → x r = 2 * (mem (4 * r + 3 + d)).val := by
    intro r hr hf
    obtain ⟨hi, _⟩ := H1 r hr hf
    simp only [hx]; rw [k1 r (by omega), if_pos hr, if_pos hf, hpow _ (by omega)]
  have hx_non : ∀ r, r < M0 → mem (4 * r + d) ≠ wN w 1 → x r = 2 * n := by
    intro r hr hf
    simp only [hx]; rw [k1 r (by omega), if_pos hr, if_neg hf, hpow _ (by omega)]
  have hx_ph : ∀ r, M0 ≤ r → r < N → x r = 2 * (r - M0) + 1 := by
    intro r hr hr'
    simp only [hx]; rw [k1 r hr', if_neg (by omega), hpow _ (by omega)]
  have hm1_other : ∀ r j, 0 < j → j < 4 → m1 (4 * r + j + d) = mem (4 * r + j + d) := by
    intro r j hj hj'; exact k2 _ (fun r' _ => by omega)
  set S : ℕ → Prop := fun i => ∃ h : i < n, X ⟨i, h⟩ ≠ none with hS
  have hA : ∀ i < n, Ex N (· = 2 * i + 1) x ∧ AtMost N (· = 2 * i + 1) x := by
    intro i hi
    constructor
    · exact ⟨M0 + i, by omega, by simp only; rw [hx_ph _ (by omega) (by omega)]; omega⟩
    · intro r r' hr hr' h1 h2
      try simp only at h1 h2
      have e : ∀ q, q < N → x q = 2 * i + 1 → q = M0 + i := by
        intro q hq hxq
        by_cases hq0 : q < M0
        · by_cases hf : mem (4 * q + d) = wN w 1
          · rw [hx_real q hq0 hf] at hxq; omega
          · rw [hx_non q hq0 hf] at hxq; omega
        · rw [hx_ph q (by omega) hq] at hxq; omega
      rw [e r hr h1, e r' hr' h2]
  have hreal_of : ∀ q i, q < N → i < n → x q = 2 * i →
      q < M0 ∧ mem (4 * q + d) = wN w 1 ∧ (mem (4 * q + 3 + d)).val = i := by
    intro q i hq hi hxq
    by_cases hq0 : q < M0
    · by_cases hf : mem (4 * q + d) = wN w 1
      · rw [hx_real q hq0 hf] at hxq; exact ⟨hq0, hf, by omega⟩
      · rw [hx_non q hq0 hf] at hxq; omega
    · rw [hx_ph q (by omega) hq] at hxq; omega
  have hB : ∀ i < n, (Ex N (· = 2 * i) x ↔ S i) ∧ AtMost N (· = 2 * i) x := by
    intro i hi
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨q, hq, hxq⟩
      obtain ⟨hq0, hf, hidx⟩ := hreal_of q i hq hi hxq
      obtain ⟨hlt, hX⟩ := H1 q hq0 hf
      refine ⟨hi, ?_⟩
      have : (⟨(mem (4 * q + 3 + d)).val, hlt⟩ : Fin n) = ⟨i, hi⟩ := Fin.ext hidx
      rw [← this, hX]; simp
    · rintro ⟨hi', hX⟩
      obtain ⟨q, hq0, hf, hidx⟩ := H3 ⟨i, hi'⟩ hX
      exact ⟨q, by omega, by simp only; rw [hx_real q hq0 hf, hidx]⟩
    · intro r r' hr hr' h1 h2
      obtain ⟨a1, b1, c1⟩ := hreal_of r i hr hi h1
      obtain ⟨a2, b2, c2⟩ := hreal_of r' i hr' hi h2
      exact H2 r r' a1 a2 b1 b2 (Fin.ext (by rw [c1, c2]))
  have hC : ∀ r < N, x r ≤ 2 * n := by
    intro r hr
    by_cases hq0 : r < M0
    · by_cases hf : mem (4 * r + d) = wN w 1
      · rw [hx_real r hq0 hf]; obtain ⟨hlt, _⟩ := H1 r hq0 hf; omega
      · rw [hx_non r hq0 hf]
    · rw [hx_ph r (by omega) hr]; omega
  -- stage 2: first sort
  obtain ⟨σ1, s1rec, s1mono, _⟩ := sortC_spec d N m1
  rw [← hm2] at s1rec s1mono
  set y : ℕ → ℕ := fun r => (m2 (4 * r + d)).val with hy
  have hyP : PermOn N x y := ⟨σ1, fun i => by
    show (m2 (4 * (i : ℕ) + d)).val = (m1 (4 * ((σ1 i : Fin N) : ℕ) + d)).val
    rw [← rec0 d m2, ← rec0 d m1, s1rec]⟩
  have hym : ∀ a b, a ≤ b → b < N → y a ≤ y b := by
    intro a b hab hb
    have := s1mono ⟨a, by omega⟩ ⟨b, hb⟩ hab
    simpa [rec0, hy] using this
  -- stages 3, 4: mark and apply
  obtain ⟨mk1, mk2⟩ := pass_range (N - 1) (markG (w := w) n d)
    (fun r r' _ _ h => by simp only [markG] at h; omega)
    (fun r r' _ _ => by simp only [markG, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false]; omega) m2
  simp only [markG, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ] at mk1 mk2
  rw [← hm3] at mk1 mk2
  obtain ⟨ap1, ap2⟩ := pass_range (N - 1) (applyG (w := w) n d)
    (fun r r' _ _ h => by simp only [applyG] at h; omega)
    (fun r r' _ _ => by simp only [applyG, List.mem_singleton]; omega) m3
  simp only [applyG, List.map_cons, List.map_nil, List.headD_cons] at ap1 ap2
  rw [← hm4] at ap1 ap2
  have hz : ∀ r < N, (m4 (4 * r + d)).val = markF n y r := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      rw [ap2 _ (fun r' _ => by omega), mk2 _ (fun r' _ => by omega)]
      simp [markF, hy]
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [ap1 r' (by omega), mk1 r' (by omega), mk2 _ (fun r'' _ => by omega)]
      simp only [markF, hy, Nat.add_sub_cancel]
      split_ifs <;> first
        | exact hpow _ (by omega)
        | rfl
        | (exfalso; exact hone_ne (by assumption))
        | (exfalso; exact hone_ne (Eq.symm (by assumption)))
        | (exfalso; exact (by assumption : ¬ (wN w 1 = wN w 1)) rfl)
        | (exfalso; omega)
        | simp_all
  have hm4_data : ∀ r j, 0 < j → j < 3 → m4 (4 * r + j + d) = m2 (4 * r + j + d) := by
    intro r j hj hj'
    rw [ap2 _ (fun r' _ => by omega), mk2 _ (fun r' _ => by omega)]
  -- stage 5: second sort
  obtain ⟨σ2, s2rec, s2mono, _⟩ := sortC_spec d N m4
  rw [← hm5] at s2rec s2mono
  set u : ℕ → ℕ := fun r => (m5 (4 * r + d)).val with hu
  have huP : PermOn N (markF n y) u := ⟨σ2, fun i => by
    show (m5 (4 * (i : ℕ) + d)).val = markF n y (σ2 i)
    rw [← rec0 d m5, s2rec, rec0, hz _ (σ2 i).2]⟩
  have hum : ∀ a b, a ≤ b → b < N → u a ≤ u b := by
    intro a b hab hb
    have := s2mono ⟨a, by omega⟩ ⟨b, hb⟩ hab
    simpa [rec0, hu] using this
  have hcore := core N n (by omega) x y u S hA hB hC hyP hym huP hum
  -- stage 6: output
  obtain ⟨o1, _⟩ := pass_range (3 * n) (outG (w := w) n d)
    (fun r r' _ _ h => by simpa [outG] using h)
    (fun r r' hr hr' => by simp only [outG, List.mem_singleton]; omega) m5
  simp only [outG, List.map_cons, List.map_nil, List.headD_cons] at o1
  rw [← hm6] at o1
  funext i
  have hi := i.2
  have e0 : m6 (3 * i + 0) = if (m5 (4 * i + d)).val % 2 = 0 ∧ (m5 (4 * i + d)).val < 2 * n
      then wN w 1 else Word.zero w := by
    rw [o1 _ (by omega)]
    rw [if_pos (by omega)]
    have h1 : (3 * (i : ℕ) + 0) / 3 = i := by omega
    have h2 : (3 * (i : ℕ) + 0) % 3 = 0 := by omega
    rw [h1, h2, Nat.add_zero]
    exact if_congr Iff.rfl rfl rfl
  have e1 : ∀ j, 0 < j → j < 3 → m6 (3 * i + j) = m5 (4 * i + j + d) := by
    intro j hj hj'
    rw [o1 _ (by omega), if_neg (by omega)]
    have h1 : (3 * (i : ℕ) + j) / 3 = i := by omega
    have h2 : (3 * (i : ℕ) + j) % 3 = j := by omega
    rw [h1, h2]
  unfold OblivHT.readArr OblivHT.decElem
  simp only
  have f0 : m6 (3 * ↑i + ↑(0 : Fin 3)) = m6 (3 * i + 0) := rfl
  have f1 : m6 (3 * ↑i + ↑(1 : Fin 3)) = m5 (4 * i + 1 + d) := e1 1 (by norm_num) (by norm_num)
  have f2 : m6 (3 * ↑i + ↑(2 : Fin 3)) = m5 (4 * i + 2 + d) := e1 2 (by norm_num) (by norm_num)
  rw [f0, f1, f2, e0]
  have hval := hcore i hi
  simp only [hu] at hval
  split_ifs with hc hd2 hd2
  · rcases hval with ⟨hu1, hSi⟩ | ⟨hu1, _⟩
    · -- the record at position i comes from input record p
      have hiN : (i : ℕ) < N := by omega
      set q := σ2 ⟨i, hiN⟩ with hq
      set p := σ1 q with hp
      have hzq : markF n y q = 2 * i := by
        rw [← hz _ q.2]; have := congrFun (s2rec ⟨i, hiN⟩) 0
        simp only [rec0] at this; rw [← this]; exact hu1
      have hyq : y q = 2 * i := by
        unfold markF at hzq; split_ifs at hzq <;> omega
      have hxp : x p = 2 * i := by
        have := congrFun (s1rec q) 0; simp only [rec0] at this
        simp only [hy] at hyq; simp only [hx]; rw [← this]; exact hyq
      obtain ⟨hp0, hf, hidx⟩ := hreal_of p i (p.2) hi hxp
      obtain ⟨hlt, hX⟩ := H1 p hp0 hf
      have hdata : ∀ j, 0 < j → j < 3 → m5 (4 * i + j + d) = mem (4 * (p : ℕ) + j + d) := by
        intro j hj hj'
        rw [sort_word s2rec ⟨i, hiN⟩ j (by omega), hm4_data _ j hj hj',
          sort_word s1rec q j (by omega), hm1_other _ j hj (by omega)]
      rw [hdata 1 (by norm_num) (by norm_num), hdata 2 (by norm_num) (by norm_num)]
      have : (⟨(mem (4 * (p : ℕ) + 3 + d)).val, hlt⟩ : Fin n) = i := Fin.ext hidx
      rw [← this, hX]
    · exfalso; omega
  · exact absurd rfl hd2
  · exact absurd hd2.symm hone_ne
  · rcases hval with ⟨hu1, _⟩ | ⟨hu1, hSi⟩
    · exfalso; apply hc; omega
    · by_contra hne
      exact hSi ⟨hi, fun h => hne h.symm⟩

end ExtractSem

end OblivRAMLib.CExt

end


-- ===== Solutions.PerfORAM.Compress =====
section

/-! # PerfORAM.Compress — renaming circuit addresses; compressing them into `[0, m + cost)`

The ∃-witnesses of `oblivious_sort` / `perfect_orp` may touch arbitrary addresses. `cmpC c m`
keeps `[0, m)` (the input/output array) fixed and packs every other touched address into
`[m, m + cost c)`. On a memory that is zero on `[m, m + cost c)`, it computes on `[0, m)`
what `c` computes on the input with zero scratch. -/

namespace PerfORAM.Circ

open OblivCircuit

variable {W : Type}

theorem gate_apply_of_not_mem (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (a : ℕ)
    (ha : ∀ i, g.addr i ≠ a) : g.apply mem ρ a = mem a := by
  unfold Gate.apply
  have : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => ha i hi
  simp only [this, dite_false]

theorem gate_apply_addr (g : Gate W) (mem : ℕ → W) (ρ : Fin g.m) (i : Fin g.k) :
    g.apply mem ρ (g.addr i) = g.f (fun j => mem (g.addr j)) ρ i := by
  unfold Gate.apply
  have h : ∃ j, g.addr j = g.addr i := ⟨i, rfl⟩
  simp only [h, dite_true]
  congr 1
  exact g.addr_inj (Classical.choose_spec h)

/-- `g` with addresses renamed by an injection. -/
def renGate (g : Gate W) (f : ℕ → ℕ) (hf : Function.Injective f) : Gate W where
  k := g.k
  addr := fun i => f (g.addr i)
  addr_inj := hf.comp g.addr_inj
  m := g.m
  m_pos := g.m_pos
  f := g.f

def renC (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) : Circuit W :=
  c.map fun g => renGate g f hf

def tapeRen (f : ℕ → ℕ) (hf : Function.Injective f) : (c : Circuit W) → Circuit.Tape (renC c f hf) ≃ c.Tape
  | [] => Equiv.refl _
  | g :: c => (Equiv.refl (Fin g.m)).prodCongr (tapeRen f hf c)

theorem renC_cost (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).cost = c.cost := by
  simp [renC, Circuit.cost, Function.comp_def, renGate]

theorem renC_length (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).length = c.length := by simp [renC]

theorem renC_arity {c : Circuit W} {K : ℕ} (h : c.MaxArity K) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxArity K := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'

theorem renC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxSample M := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'

theorem renC_det {c : Circuit W} (h : c.Deterministic) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).Deterministic := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'

theorem renGate_apply_img (g : Gate W) (f : ℕ → ℕ) (hf : Function.Injective f) (mem : ℕ → W)
    (ρ : Fin g.m) (b : ℕ) : (renGate g f hf).apply mem ρ (f b) = g.apply (fun b => mem (f b)) ρ b := by
  by_cases h : ∃ i, g.addr i = b
  · obtain ⟨i, rfl⟩ := h
    have e1 := gate_apply_addr (renGate g f hf) mem ρ i
    have e2 := gate_apply_addr g (fun b => mem (f b)) ρ i
    exact e1.trans e2.symm
  · rw [gate_apply_of_not_mem g _ ρ b (fun i hi => h ⟨i, hi⟩)]
    apply gate_apply_of_not_mem
    intro i hi; exact h ⟨i, hf hi⟩

theorem run_renC_img (f : ℕ → ℕ) (hf : Function.Injective f) : ∀ (c : Circuit W)
    (t : (renC c f hf).Tape) (mem : ℕ → W),
    (fun b => Circuit.run (renC c f hf) t mem (f b)) = Circuit.run c (tapeRen f hf c t) (fun b => mem (f b))
  | [], _, _ => rfl
  | g :: c, t, mem => by
      obtain ⟨ρ, t⟩ := t
      show (fun b => Circuit.run (renC c f hf) t ((renGate g f hf).apply mem ρ) (f b)) =
        Circuit.run c (tapeRen f hf c t) (g.apply (fun b => mem (f b)) ρ)
      rw [run_renC_img f hf c t]
      congr 1; funext b; exact renGate_apply_img g f hf mem ρ b

/-- Cells no gate touches keep their contents. -/
theorem run_untouched : ∀ (c : Circuit W) (t : c.Tape) (mem : ℕ → W) (a : ℕ),
    (∀ g ∈ c, ∀ i, g.addr i ≠ a) → Circuit.run c t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run c t (g.apply mem ρ) a = _
      rw [run_untouched c t _ a (fun g' hg' => ha g' (by simp [hg'])),
        gate_apply_of_not_mem g mem ρ a (ha g (by simp))]

/-- Locality: the run on a set `B` containing all touched cells depends only on `mem` on `B`. -/
theorem run_local (B : Set ℕ) : ∀ (c : Circuit W), (∀ g ∈ c, ∀ i, g.addr i ∈ B) →
    ∀ (t : c.Tape) (m1 m2 : ℕ → W), (∀ a ∈ B, m1 a = m2 a) →
      ∀ a ∈ B, Circuit.run c t m1 a = Circuit.run c t m2 a
  | [], _, _, _, _, h => h
  | g :: c, hB, t, m1, m2, h => by
      obtain ⟨ρ, t⟩ := t
      show ∀ a ∈ B, Circuit.run c t (g.apply m1 ρ) a = Circuit.run c t (g.apply m2 ρ) a
      apply run_local B c (fun g' hg' => hB g' (by simp [hg']))
      intro a ha
      by_cases hx : ∃ i, g.addr i = a
      · obtain ⟨i, rfl⟩ := hx
        rw [gate_apply_addr, gate_apply_addr]
        congr 1; funext j; exact h _ (hB g (by simp) j)
      · rw [gate_apply_of_not_mem g _ ρ a (fun i hi => hx ⟨i, hi⟩),
          gate_apply_of_not_mem g _ ρ a (fun i hi => hx ⟨i, hi⟩)]
        exact h a ha

/-- All touched addresses. -/
def addrs (c : Circuit W) : Finset ℕ := (c.flatMap fun g => List.ofFn g.addr).toFinset

theorem mem_addrs {c : Circuit W} {g : Gate W} (hg : g ∈ c) (i : Fin g.k) : g.addr i ∈ addrs c := by
  simp only [addrs, List.mem_toFinset, List.mem_flatMap, List.mem_ofFn]
  exact ⟨g, hg, i, rfl⟩

theorem card_addrs_le (c : Circuit W) : (addrs c).card ≤ c.cost := by
  unfold addrs
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_flatMap]
  simp [Circuit.cost, Function.comp_def]

/-- The compression map: identity below `m`, rank among `A ∩ [m, ∞)` above `m` on `A`,
far away elsewhere. -/
def cmpMap (m : ℕ) (A : Finset ℕ) (a : ℕ) : ℕ :=
  if a < m then a else if a ∈ A then m + (A.filter fun b => m ≤ b ∧ b < a).card else m + A.card + a

theorem rank_lt (m : ℕ) (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) :
    (A.filter fun b => m ≤ b ∧ b < a).card < A.card :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => by
    have := h ha; simp at this⟩

theorem rank_strict (m : ℕ) (A : Finset ℕ) (a a' : ℕ) (ha : a ∈ A) (hm : m ≤ a) (h : a < a') :
    (A.filter fun b => m ≤ b ∧ b < a).card < (A.filter fun b => m ≤ b ∧ b < a').card := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, by omega⟩
  · have : a ∈ A.filter fun b => m ≤ b ∧ b < a := hsub (by simp [ha, hm, h])
    simp at this

theorem cmpMap_inj (m : ℕ) (A : Finset ℕ) : Function.Injective (cmpMap m A) := by
  have key : ∀ a a', a < a' → cmpMap m A a ≠ cmpMap m A a' := by
    intro a a' h
    have r1 : a ∈ A → (A.filter fun b => m ≤ b ∧ b < a).card < A.card := rank_lt m A a
    have r2 : a' ∈ A → (A.filter fun b => m ≤ b ∧ b < a').card < A.card := rank_lt m A a'
    have r3 : a ∈ A → m ≤ a → (A.filter fun b => m ≤ b ∧ b < a).card <
        (A.filter fun b => m ≤ b ∧ b < a').card := fun h3 hm => rank_strict m A a a' h3 hm h
    unfold cmpMap
    by_cases h1 : a < m <;> by_cases h2 : a' < m <;> by_cases h3 : a ∈ A <;> by_cases h4 : a' ∈ A <;>
      simp only [h1, h2, h3, h4, if_true, if_false, true_implies, false_implies, not_lt] at r1 r2 r3 ⊢ <;>
      omega
  intro a a' h
  rcases lt_trichotomy a a' with h' | h' | h'
  · exact absurd h (key a a' h')
  · exact h'
  · exact absurd h.symm (key a' a h')

/-- The compressed circuit. -/
def cmpC (c : Circuit W) (m : ℕ) : Circuit W := renC c (cmpMap m (addrs c)) (cmpMap_inj m _)

theorem cmpC_cost (c : Circuit W) (m : ℕ) : (cmpC c m).cost = c.cost := renC_cost _ _ _
theorem cmpC_length (c : Circuit W) (m : ℕ) : (cmpC c m).length = c.length := renC_length _ _ _

theorem cmpC_addr_lt (c : Circuit W) (m : ℕ) : ∀ g ∈ cmpC c m, ∀ i, g.addr i < m + c.cost := by
  intro g hg i
  simp only [cmpC, renC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  show cmpMap m (addrs c) (g'.addr i) < _
  unfold cmpMap
  have hA := mem_addrs hg' i
  have := card_addrs_le c
  split_ifs with h
  · omega
  · have := rank_lt m _ _ hA; omega

/-- **Compression.** If `mem` is zero (`z`) on `[m, m + cost c)`, then on `[0, m)` the compressed
circuit computes what `c` computes from `mem` restricted to `[0, m)` (zero elsewhere). -/
theorem cmpC_spec (c : Circuit W) (m : ℕ) (z : W) (t : (cmpC c m).Tape) (mem : ℕ → W)
    (hz : ∀ a, m ≤ a → a < m + c.cost → mem a = z) (a : ℕ) (ha : a < m) :
    Circuit.run (cmpC c m) t mem a =
      Circuit.run c (tapeRen _ _ c t) (fun b => if b < m then mem b else z) a := by
  have h1 := congrFun (run_renC_img (cmpMap m (addrs c)) (cmpMap_inj m _) c t mem) a
  have hfa : cmpMap m (addrs c) a = a := by simp [cmpMap, ha]
  simp only [hfa] at h1
  refine h1.trans ?_
  apply run_local ({b | b < m} ∪ ↑(addrs c)) c (fun g hg i => Or.inr (mem_addrs hg i))
  · intro b hb
    by_cases hbm : b < m
    · simp [cmpMap, hbm]
    · have hbA : b ∈ addrs c := by
        rcases hb with hb | hb
        · exact absurd hb hbm
        · exact hb
      rw [if_neg hbm]
      apply hz
      · simp [cmpMap, hbm, hbA]
      · simp only [cmpMap, if_neg hbm, if_pos hbA]
        have := rank_lt m _ _ hbA; have := card_addrs_le c; omega
  · exact Or.inl ha

theorem cmpC_frame (c : Circuit W) (m : ℕ) (t : (cmpC c m).Tape) (mem : ℕ → W) (a : ℕ)
    (ha : m + c.cost ≤ a) : Circuit.run (cmpC c m) t mem a = mem a :=
  run_untouched _ t mem a fun g hg i h => by have := cmpC_addr_lt c m g hg i; omega

end PerfORAM.Circ

end


-- ===== Solutions.PerfORAM.Phase =====
section

/-! # PerfORAM.Phase — the perfect ORP as a relocatable phase with exact output law

From the ∃-statement of `OptShuffle.perfect_orp` (taken as a hypothesis `ORPStmt`), build a
circuit acting on the records at `[S, S + s n)`, with scratch `[S + s n, S + s n + B)` that must
be zero before and is zero after, whose final memory is distributed exactly as
`writeRecs mem S (x ∘ π)` for a uniform permutation `π`. -/

namespace PerfORAM.Circ

open OblivCircuit

variable {W : Type}

def tapeAppend : (c₁ c₂ : Circuit W) → Circuit.Tape (c₁ ++ c₂) ≃ c₁.Tape × c₂.Tape
  | [], c₂ => (Equiv.punitProd _).symm
  | g :: c₁, c₂ =>
      ((Equiv.refl (Fin g.m)).prodCongr (tapeAppend c₁ c₂)).trans (Equiv.prodAssoc _ _ _).symm

theorem run_append : (c₁ c₂ : Circuit W) → (t : Circuit.Tape (c₁ ++ c₂)) → (mem : ℕ → W) →
    Circuit.run (c₁ ++ c₂) t mem =
      Circuit.run c₂ (tapeAppend c₁ c₂ t).2 (Circuit.run c₁ (tapeAppend c₁ c₂ t).1 mem)
  | [], c₂, t, mem => rfl
  | g :: c₁, c₂, t, mem => by
      show Circuit.run (c₁ ++ c₂) t.2 (g.apply mem t.1) = _
      rw [run_append c₁ c₂ t.2]
      rfl

theorem cost_append (c₁ c₂ : Circuit W) : Circuit.cost (c₁ ++ c₂) = c₁.cost + c₂.cost := by
  simp [Circuit.cost]

/-- A one-cell deterministic gate writing `v`. -/
def setGate (a : ℕ) (v : W) : Gate W where
  k := 1
  addr := fun _ => a
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ _ => v

theorem setGate_apply (a : ℕ) (v : W) (mem : ℕ → W) (ρ : Fin (setGate a v).m) :
    (setGate a v).apply mem ρ = Function.update mem a v := by
  funext b
  by_cases h : b = a
  · subst h; rw [Function.update_self]
    exact gate_apply_addr (setGate b v) mem ρ ⟨0, Nat.one_pos⟩
  · rw [Function.update_of_ne h]
    exact gate_apply_of_not_mem _ _ _ _ (fun _ h' => h h'.symm)

/-- Zero (write `z` to) the cells `[lo, lo + len)`. -/
def fillC (lo len : ℕ) (z : W) : Circuit W := (List.range len).map fun i => setGate (lo + i) z

theorem fillC_cost (lo len : ℕ) (z : W) : (fillC lo len z).cost = len := by
  simp [fillC, Circuit.cost, setGate, Function.comp_def]

theorem fillC_det (lo len : ℕ) (z : W) : (fillC lo len z).Deterministic := by
  intro g hg; simp only [fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; rfl

theorem fillC_arity (lo len : ℕ) (z : W) : (fillC lo len z).MaxArity 1 := by
  intro g hg; simp only [fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; exact le_rfl

theorem fillC_addr (lo len : ℕ) (z : W) : ∀ g ∈ fillC lo len z, ∀ i, lo ≤ g.addr i ∧ g.addr i < lo + len := by
  intro g hg i; simp only [fillC, List.mem_map, List.mem_range] at hg; obtain ⟨j, hj, rfl⟩ := hg
  simp [setGate]; omega

theorem run_fillC (lo z) : ∀ (len : ℕ) (t : (fillC lo len z).Tape) (mem : ℕ → W),
    Circuit.run (fillC lo len z) t mem = fun a => if lo ≤ a ∧ a < lo + len then z else mem a := by
  intro len
  induction len with
  | zero => intro t mem; funext a; simp only [fillC, List.range_zero, List.map_nil]; rw [if_neg (by omega)]; rfl
  | succ len ih =>
    intro t mem
    have hsplit : fillC lo (len + 1) z = fillC lo len z ++ [setGate (lo + len) z] := by
      simp [fillC, List.range_succ]
    revert t; rw [hsplit]; intro t
    rw [run_append, ih]
    obtain ⟨ρ, u⟩ := (tapeAppend (fillC lo len z) [setGate (lo + len) z] t).2
    show (setGate (lo + len) z).apply _ ρ = _
    rw [setGate_apply]
    funext a
    by_cases ha : a = lo + len
    · subst ha; rw [Function.update_self, if_pos (by omega)]
    · rw [Function.update_of_ne ha]
      by_cases h : lo ≤ a ∧ a < lo + len
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

/-- Shift every address by `S`. -/
def shiftC (c : Circuit W) (S : ℕ) : Circuit W :=
  renC c (fun a => a + S) (fun a b h => by simpa using h)

theorem run_shiftC_low (c : Circuit W) (S : ℕ) (t : (shiftC c S).Tape) (mem : ℕ → W) (a : ℕ)
    (ha : a < S) : Circuit.run (shiftC c S) t mem a = mem a :=
  run_untouched _ t mem a fun g hg i h => by
    simp only [shiftC, renC, List.mem_map] at hg; obtain ⟨g', -, rfl⟩ := hg
    simp [renGate] at h; omega

theorem run_shiftC_high (c : Circuit W) (S : ℕ) (t : (shiftC c S).Tape) (mem : ℕ → W) (b : ℕ) :
    Circuit.run (shiftC c S) t mem (b + S) =
      Circuit.run c (tapeRen _ _ c t) (fun b => mem (b + S)) b :=
  congrFun (run_renC_img _ _ c t mem) b

end PerfORAM.Circ

namespace PerfORAM

open OblivCircuit Circ

/-- The statement of the accepted `OptShuffle.perfect_orp`. -/
def ORPStmt : Prop := ∀ (w s n : ℕ), 0 < s → n < 2 ^ w →
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) ∧
      ∀ (x y : Fin n → Rec w s),
        c.prob (fun t => OptShuffle.output c t x = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y)

/-- Overwrite the records at `[S, S + s n)` by `y`. -/
def writeRecs {w s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) : ℕ → Word w :=
  fun a => if h : S ≤ a ∧ a < S + s * n then
    have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
    y ⟨(a - S) / s, (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; omega)⟩ ⟨(a - S) % s, Nat.mod_lt _ hs⟩
  else mem a

theorem map_uniform_eq_of_prob {α Ω : Type} [Fintype Ω] [Nonempty Ω] {n : ℕ} (c : Circuit α)
    [Nonempty c.Tape] (f : c.Tape → Ω) (g : Equiv.Perm (Fin n) → Ω)
    (h : ∀ y, c.prob (fun t => f t = y) = uprob (fun π => g π = y)) :
    (PMF.uniformOfFintype c.Tape).map f = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map g := by
  classical
  have key : ∀ {T : Type} [Fintype T] [Nonempty T] (F : T → Ω) (y : Ω),
      ((PMF.uniformOfFintype T).map F y).toReal = uprob (fun t => F t = y) := by
    intro T _ _ F y
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    unfold uprob
    simp only [ENNReal.toReal_natCast, div_eq_mul_inv]
    simp_rw [eq_comm (a := y)]
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), key, key]
  exact h y

end PerfORAM

namespace PerfORAM

open OblivCircuit Circ

instance tapeNe {W : Type} : (c : Circuit W) → Nonempty c.Tape
  | [] => ⟨PUnit.unit⟩
  | g :: c => ⟨(⟨0, g.m_pos⟩, (tapeNe c).some)⟩

theorem uniform_map_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.fst = PMF.uniformOfFintype A := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem map_uniform_equiv {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) (F : B → C) :
    (PMF.uniformOfFintype A).map (F ∘ e) = (PMF.uniformOfFintype B).map F := by
  classical
  rw [← PMF.map_comp]
  congr 1
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp

theorem readRecs_view_load {w s n S : ℕ} (hs : 0 < s) (mem : ℕ → Word w) :
    (fun b => if b < s * n then mem (b + S) else Word.zero w) = loadRecs (readRecs w s n S mem) := by
  funext b
  unfold loadRecs readRecs
  by_cases hb : b < s * n
  · rw [if_pos hb, dif_pos hb]
    congr 1
    have := Nat.div_add_mod b s
    simp only; omega
  · rw [if_neg hb, dif_neg hb]

/-- **The ORP phase.** -/
theorem orp_phase (hORP : ORPStmt) (w s n S : ℕ) (hs : 0 < s) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 * (2 ^ 1003 * s * n * (Nat.clog 2 n + 1)) ∧
      (∀ g ∈ c, ∀ i, S ≤ g.addr i ∧ g.addr i < S + s * n + 2 ^ 1003 * s * n * (Nat.clog 2 n + 1)) ∧
      ∀ mem : ℕ → Word w,
        (∀ a, S + s * n ≤ a → a < S + s * n + 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) → mem a = Word.zero w) →
        (PMF.uniformOfFintype c.Tape).map (fun t => c.run t mem) =
          (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
            (fun π : Equiv.Perm (Fin n) => writeRecs mem S (readRecs w s n S mem ∘ ⇑π)) := by
  classical
  set B := 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) with hB
  obtain ⟨c0, har, hsm, hcost, hprob⟩ := hORP w s n hs hn
  let c1 := shiftC (cmpC c0 (s * n)) S
  let c2 := fillC (S + s * n) B (Word.zero w)
  refine ⟨c1 ++ c2, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact renC_arity (renC_arity har _ _) _ _ g hg
    · exact (fillC_arity _ _ _ g hg).trans (by norm_num)
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact renC_sample (renC_sample hsm _ _) _ _ g hg
    · rw [fillC_det _ _ _ g hg]; exact Nat.one_le_two_pow
  · rw [cost_append, fillC_cost]
    have hc1 : c1.cost = c0.cost := by
      simp [c1, shiftC, renC, cmpC, Circuit.cost, renGate, Function.comp_def]
    rw [hc1]; omega
  · intro g hg i
    rcases List.mem_append.mp hg with hg | hg
    · simp only [c1, shiftC, renC, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have := cmpC_addr_lt c0 (s * n) g' hg' i
      simp only [renGate]; omega
    · have := fillC_addr _ _ _ g hg i; omega
  · intro mem hz
    -- pointwise form of the run
    have hrun : ∀ t : (c1 ++ c2).Tape, (c1 ++ c2).run t mem =
        writeRecs mem S (OptShuffle.output c0
          (tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) (tapeAppend c1 c2 t).1)) (readRecs w s n S mem)) := by
      intro t
      rw [run_append, run_fillC]
      funext a
      unfold writeRecs
      by_cases hf : S + s * n ≤ a ∧ a < S + s * n + B
      · rw [if_pos hf, dif_neg (by omega), hz a hf.1 hf.2]
      · rw [if_neg hf]
        by_cases haS : a < S
        · rw [run_shiftC_low _ _ _ _ _ haS, dif_neg (by omega)]
        · obtain ⟨b, rfl⟩ : ∃ b, a = b + S := ⟨a - S, by omega⟩
          rw [run_shiftC_high]
          by_cases hb : b < s * n
          · rw [cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => hz (a + S) (by omega) (by omega)) b hb,
              dif_pos (by omega)]
            rw [readRecs_view_load hs]
            unfold OptShuffle.output readRecs
            congr 1
            have := Nat.div_add_mod b s
            simp only [Nat.add_sub_cancel]; omega
          · rw [cmpC_frame c0 (s * n) _ _ b (by omega), dif_neg (by omega)]
    simp_rw [hrun]
    -- reduce the tape
    let φ : (c1 ++ c2).Tape ≃ c0.Tape × c2.Tape :=
      (tapeAppend c1 c2).trans ((tapeRen _ _ (cmpC c0 (s * n))).trans (tapeRen _ _ c0) |>.prodCongr (Equiv.refl _))
    have : (fun t : (c1 ++ c2).Tape => writeRecs mem S (OptShuffle.output c0
          (tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) (tapeAppend c1 c2 t).1)) (readRecs w s n S mem))) =
        ((fun u => writeRecs mem S (OptShuffle.output c0 u (readRecs w s n S mem))) ∘ Prod.fst) ∘ φ := rfl
    rw [this, map_uniform_equiv, ← PMF.map_comp, uniform_map_fst]
    rw [show (fun u => writeRecs mem S (OptShuffle.output c0 u (readRecs w s n S mem))) =
      writeRecs mem S ∘ (fun u => OptShuffle.output c0 u (readRecs w s n S mem)) from rfl, ← PMF.map_comp]
    rw [map_uniform_eq_of_prob c0 (fun u => OptShuffle.output c0 u (readRecs w s n S mem))
      (fun π : Equiv.Perm (Fin n) => readRecs w s n S mem ∘ ⇑π) (fun y => hprob _ y), PMF.map_comp]
    rfl

end PerfORAM

namespace PerfORAM

open OblivCircuit Circ

/-- The statement of the accepted `OptCompact.oblivious_sort`. -/
def SortStmt : Prop := ∀ (w s n : ℕ) (hs : 0 < s) (key : Word w → ℕ),
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧
      c.cost ≤ 10 ^ 65 * s * n * Nat.clog 2 n ∧
      ∃ σ : (Fin n → ℕ) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (t : c.Tape),
        readRecs w s n 0 (c.run t (loadRecs x)) = x ∘ σ (fun i => key (OptCompact.header hs (x i))) ∧
        OptCompact.IsSortedBy (fun r => key (OptCompact.header hs r)) x
          (readRecs w s n 0 (c.run t (loadRecs x)))

/-- **The sort phase**: sorts the records at `[S, S + s n)` by `key` of word `0`, scratch
`[S + s n, S + s n + B)` zero before and after. -/
theorem sort_phase (hSort : SortStmt) (w s n S : ℕ) (hs : 0 < s) (key : Word w → ℕ) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧
      c.cost ≤ 2 * (10 ^ 65 * s * n * Nat.clog 2 n) ∧
      (∀ g ∈ c, ∀ i, S ≤ g.addr i ∧ g.addr i < S + s * n + 10 ^ 65 * s * n * Nat.clog 2 n) ∧
      ∃ σ : (Fin n → ℕ) → Equiv.Perm (Fin n),
      ∀ (mem : ℕ → Word w) (t : c.Tape),
        (∀ a, S + s * n ≤ a → a < S + s * n + 10 ^ 65 * s * n * Nat.clog 2 n → mem a = Word.zero w) →
        c.run t mem = writeRecs mem S (readRecs w s n S mem ∘
          σ (fun i => key (OptCompact.header hs (readRecs w s n S mem i)))) ∧
        OptCompact.IsSortedBy (fun r => key (OptCompact.header hs r)) (readRecs w s n S mem)
          (readRecs w s n S mem ∘ σ (fun i => key (OptCompact.header hs (readRecs w s n S mem i)))) := by
  classical
  set B := 10 ^ 65 * s * n * Nat.clog 2 n with hB
  obtain ⟨c0, hdet, har, hcost, σ, hsort⟩ := hSort w s n hs key
  let c1 := shiftC (cmpC c0 (s * n)) S
  let c2 := fillC (S + s * n) B (Word.zero w)
  refine ⟨c1 ++ c2, ?_, ?_, ?_, ?_, σ, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact renC_det (renC_det hdet _ _) _ _ g hg
    · exact fillC_det _ _ _ g hg
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact renC_arity (renC_arity har _ _) _ _ g hg
    · exact (fillC_arity _ _ _ g hg).trans (by norm_num)
  · rw [cost_append, fillC_cost]
    have hc1 : c1.cost = c0.cost := by
      simp [c1, shiftC, renC, cmpC, Circuit.cost, renGate, Function.comp_def]
    rw [hc1]; omega
  · intro g hg i
    rcases List.mem_append.mp hg with hg | hg
    · simp only [c1, shiftC, renC, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have := cmpC_addr_lt c0 (s * n) g' hg' i
      simp only [renGate]; omega
    · have := fillC_addr _ _ _ g hg i; omega
  · intro mem t hz
    set x := readRecs w s n S mem with hx
    set u := tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) (tapeAppend c1 c2 t).1)
    obtain ⟨h1, h2⟩ := hsort x u
    refine ⟨?_, by rw [← h1]; exact h2⟩
    rw [← h1, run_append, run_fillC]
    funext a
    unfold writeRecs
    by_cases hf : S + s * n ≤ a ∧ a < S + s * n + B
    · rw [if_pos hf, dif_neg (by omega), hz a hf.1 hf.2]
    · rw [if_neg hf]
      by_cases haS : a < S
      · rw [run_shiftC_low _ _ _ _ _ haS, dif_neg (by omega)]
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + S := ⟨a - S, by omega⟩
        rw [run_shiftC_high]
        by_cases hb : b < s * n
        · rw [cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => hz (a + S) (by omega) (by omega)) b hb,
            dif_pos (by omega)]
          rw [readRecs_view_load hs]
          unfold readRecs
          congr 1
          have := Nat.div_add_mod b s
          simp only [Nat.add_sub_cancel]; omega
        · rw [cmpC_frame c0 (s * n) _ _ b (by omega), dif_neg (by omega)]

end PerfORAM

end


-- ===== Solutions.PerfORAM.SortS =====
section

/-! # In-place sort of `s`-word records (concrete AKS network, footprint = the array)

`sortS s n d key`: the Girving AKS/Seiferas network on `n` records of `s` words at base `d`,
keyed by `key (word 0)`. It touches only `[d, d + s n)`. Generalises `CExt.sortC_spec`. -/

namespace PerfORAM

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt

variable {w : ℕ}

noncomputable def sortS (s n d : ℕ) (key : Word w → ℕ) : Circuit (Word w) :=
  OptShuffleAux.shiftC (netC s key (network n).comparators) d

theorem det_sortS (s n d : ℕ) (key : Word w → ℕ) : (sortS s n d key).Deterministic :=
  det_shiftC d _ (det_netC _ _)

theorem arity_sortS (s n d : ℕ) (key : Word w → ℕ) : (sortS s n d key).MaxArity 8 :=
  arity_shiftC d _ (MaxArity.mono (arity_netC _ _) (by norm_num))

theorem cost_sortS (s n d : ℕ) (key : Word w → ℕ) :
    (sortS s n d key).cost ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
  unfold sortS; rw [OptShuffleAux.shiftC_cost]
  have h1 := cost_netC_le (w := w) (s := s) key (network n).comparators
  have h2 := network_size_le n
  unfold ComparatorNetwork.size at h2
  calc Circuit.cost (netC s key (network n).comparators)
      ≤ (network n).comparators.length * (4 * s) := h1
    _ ≤ 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s) := Nat.mul_le_mul_right _ h2
    _ ≤ 10 ^ 65 * s * n * Nat.clog 2 n := by
      have : 705 * 10 ^ 61 * 4 ≤ 10 ^ 65 := by norm_num
      calc 705 * 10 ^ 61 * n * Nat.clog 2 n * (4 * s)
          = (705 * 10 ^ 61 * 4) * (s * n * Nat.clog 2 n) := by ring
        _ ≤ 10 ^ 65 * (s * n * Nat.clog 2 n) := Nat.mul_le_mul_right _ this
        _ = _ := by ring

theorem netC_addr (s : ℕ) (key : Word w → ℕ) (n : ℕ) (hs : 0 < s) (cs : List (Comparator n)) :
    ∀ g ∈ netC s key cs, ∀ i, g.addr i < s * n := by
  intro g hg i
  simp only [netC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨c, _, rfl⟩, hg⟩ := hg
  simp only [compC, recSwapC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨j, _, rfl⟩, hg⟩ := hg
  unfold wordSwapC at hg
  split_ifs at hg with h
  · simp only [cswapC, opC, List.mem_singleton] at hg
    subst hg
    have hmem : ∀ a ∈ cellsJ s c.i c.j j.val, a < s * n := by
      intro a ha
      have hi := c.i.2; have hj := c.j.2; have hjs := j.2
      have e1 : s * c.i + j < s * n := by nlinarith
      have e2 : s * c.j + j < s * n := by nlinarith
      unfold cellsJ at ha
      split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega
    exact hmem _ (List.get_mem _ _)
  · simp at hg

theorem addr_sortS (s n d : ℕ) (key : Word w → ℕ) (hs : 0 < s) :
    ∀ g ∈ sortS s n d key, ∀ i, d ≤ g.addr i ∧ g.addr i < d + s * n := by
  intro g hg i
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  have := netC_addr s key n hs _ g' hg' i
  simp [OptShuffleAux.shiftGate]; omega

/-- **In-place sort.** -/
theorem sortS_spec (s n d : ℕ) (hs : 0 < s) (key : Word w → ℕ) (mem : ℕ → Word w)
    (t : (sortS s n d key).Tape) :
    Circuit.run (sortS s n d key) t mem = writeRecs mem d (readRecs w s n d mem ∘
      permOf (network n).comparators (fun i => key (header hs (readRecs w s n d mem i)))) ∧
    Monotone (fun i => key (header hs ((readRecs w s n d mem ∘
      permOf (network n).comparators (fun i => key (header hs (readRecs w s n d mem i)))) i))) := by
  set R : ℕ → Rec w s := unlay s (fun b => mem (b + d)) with hRdef
  set y : Fin n → Rec w s := fun i => R i with hydef
  have hyR : extM y R = R := funext fun r => by unfold extM; split_ifs <;> rfl
  have hR : (fun b => mem (b + d)) = lay hs (extM y R) := by rw [hyR, lay_unlay]
  set cs := (network n).comparators
  have hy : readRecs w s n d mem = y := by
    funext i j; simp only [readRecs, hydef, hRdef, unlay]; congr 1; omega
  have hfold := fold_recAct_eq hs key cs y
  set F := cs.foldl (fun y c => recAct hs key c y) y with hF
  have hrun : Circuit.run (sortS s n d key) t mem =
      fun a => if a < d then mem a else lay hs (extM F R) (a - d) := by
    rw [run_eq_runD _ (det_sortS s n d key)]
    unfold sortS; rw [runD_shiftC, hR, runD_netC_ext]
  rw [hy]
  refine ⟨?_, ?_⟩
  · rw [hrun, ← hfold]
    funext a
    unfold writeRecs
    by_cases h1 : a < d
    · rw [if_pos h1, dif_neg (by omega)]
    rw [if_neg h1]
    by_cases h2 : d ≤ a ∧ a < d + s * n
    · rw [dif_pos h2]
      simp only [lay, extM]
      rw [dif_pos (by
        have := (Nat.div_lt_iff_lt_mul hs).2 (show a - d < n * s by rw [Nat.mul_comm]; omega)
        exact this)]
    · rw [dif_neg h2]
      simp only [lay, extM]
      rw [dif_neg (by
        intro hc
        have := Nat.div_mul_le_self (a - d) s
        have : s * n ≤ a - d := by omega
        have := (Nat.le_div_iff_mul_le hs).2 (show n * s ≤ a - d by rw [Nat.mul_comm]; exact this)
        omega)]
      simp only [hRdef, unlay]
      congr 1
      have := Nat.div_add_mod (a - d) s
      omega
  · have hk := keys_fold_recAct hs key cs y
    have hmono := network_sorts n ℕ (fun i => key (header hs (y i)))
    unfold ComparatorNetwork.exec at hmono
    intro a b hab
    have := hmono hab
    rw [← hk] at this
    rw [← hfold]
    exact this

end PerfORAM

end


-- ===== Solutions.OptShuffle.Block =====
section

/-! `blockPerm` is a bijection onto the stabilizer of the first block. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-- Indicator of the first block. -/
def firstBlock (n₀ n₁ : ℕ) : Fin (n₀ + n₁) → Bool := fun i => decide ((i : ℕ) < n₀)

theorem blockPerm_castAdd {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
    (i : Fin n₀) : OptShuffle.blockPerm π₀ π₁ (Fin.castAdd n₁ i) = Fin.castAdd n₁ (π₀ i) := by
  simp [OptShuffle.blockPerm]

theorem blockPerm_natAdd {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
    (j : Fin n₁) : OptShuffle.blockPerm π₀ π₁ (Fin.natAdd n₀ j) = Fin.natAdd n₀ (π₁ j) := by
  simp [OptShuffle.blockPerm]

/-- `(π₀, π₁) ↦ blockPerm π₀ π₁`. -/
def bP {n₀ n₁ : ℕ} (p : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) : Equiv.Perm (Fin (n₀ + n₁)) :=
  OptShuffle.blockPerm p.1 p.2

theorem bP_pres {n₀ n₁ : ℕ} (p : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) :
    firstBlock n₀ n₁ ∘ bP p = firstBlock n₀ n₁ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Function.comp, bP, blockPerm_castAdd, firstBlock, Fin.coe_castAdd]
    simp
  · simp only [Function.comp, bP, blockPerm_natAdd, firstBlock, Fin.coe_natAdd]
    simp

theorem bP_inj {n₀ n₁ : ℕ} : Function.Injective (bP (n₀ := n₀) (n₁ := n₁)) := by
  rintro ⟨π₀, π₁⟩ ⟨π₀', π₁'⟩ h
  simp only [bP] at h
  have h0 : π₀ = π₀' := by
    ext i
    have := congrArg (fun f : Equiv.Perm (Fin (n₀ + n₁)) => (f (Fin.castAdd n₁ i) : ℕ)) h
    simpa [blockPerm_castAdd] using this
  have h1 : π₁ = π₁' := by
    ext j
    have := congrArg (fun f : Equiv.Perm (Fin (n₀ + n₁)) => (f (Fin.natAdd n₀ j) : ℕ)) h
    simpa [blockPerm_natAdd] using this
  rw [h0, h1]

theorem bP_surj {n₀ n₁ : ℕ} (ρ : Equiv.Perm (Fin (n₀ + n₁)))
    (hρ : firstBlock n₀ n₁ ∘ ρ = firstBlock n₀ n₁) : ∃ p, bP p = ρ := by
  have hm : ∀ k, ((ρ k : ℕ) < n₀ ↔ (k : ℕ) < n₀) := by
    intro k
    have := congrFun hρ k
    simp only [Function.comp, firstBlock] at this
    simpa using this
  let f₀ : Fin n₀ → Fin n₀ := fun i => ⟨ρ (Fin.castAdd n₁ i), (hm _).2 (by simp)⟩
  let f₁ : Fin n₁ → Fin n₁ := fun j => ⟨ρ (Fin.natAdd n₀ j) - n₀, by
    have h1 : ¬ ((ρ (Fin.natAdd n₀ j) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have := (ρ (Fin.natAdd n₀ j)).2
    omega⟩
  have hf₀ : Function.Injective f₀ := by
    intro a b h
    have : ρ (Fin.castAdd n₁ a) = ρ (Fin.castAdd n₁ b) := Fin.ext (by simpa [f₀] using h)
    have := ρ.injective this
    exact Fin.castAdd_injective _ _ this
  have hf₁ : Function.Injective f₁ := by
    intro a b h
    have ha : ¬ ((ρ (Fin.natAdd n₀ a) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have hb : ¬ ((ρ (Fin.natAdd n₀ b) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have h' : (ρ (Fin.natAdd n₀ a) : ℕ) = ρ (Fin.natAdd n₀ b) := by
      simp only [f₁, Fin.mk.injEq] at h; omega
    have := ρ.injective (Fin.ext h')
    exact Fin.natAdd_injective _ _ this
  let π₀ := Equiv.ofBijective f₀ (Finite.injective_iff_bijective.1 hf₀)
  let π₁ := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.1 hf₁)
  refine ⟨(π₀, π₁), ?_⟩
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [bP, blockPerm_castAdd, Fin.coe_castAdd]
    rfl
  · simp only [bP, blockPerm_natAdd, Fin.coe_natAdd]
    have h1 : ¬ ((ρ (Fin.natAdd n₀ j) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    show n₀ + ((ρ (Fin.natAdd n₀ j) : ℕ) - n₀) = _
    omega

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.RD =====
section

/-! Claim 6.7 (IntersperseRD), conditional on the distribution statement (Theorem 5.21). -/

namespace OptShuffleAux

open OblivCircuit OptCompact Finset

/-- The statement of `OptCompact.distribution` (Theorem 5.21), verbatim. -/
def DistStmt : Prop :=
  ∀ (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w),
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * s * n ∧
      ∃ σ : (Fin n → Bool) → (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (A : Fin n → Bool),
        countMarked (fun r => mark (header hs r)) x = (Finset.univ.filter fun i => A i = true).card →
        ∀ t : c.Tape,
          readRecs w s n 0 (c.run t (loadRecsBits x A))
              = x ∘ σ (fun i => mark (header hs (x i))) A ∧
          IsDistribution (fun r => mark (header hs r)) x A
            (readRecs w s n 0 (c.run t (loadRecsBits x A)))

theorem loadRecs_header {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) (i : Fin n) :
    loadRecs x (s * i) = header hs (x i) := by
  have h : s * i < s * n := Nat.mul_lt_mul_of_pos_left i.2 hs
  unfold loadRecs header
  rw [dif_pos h]
  have e1 : (⟨s * i / s, by rw [Nat.mul_div_cancel_left _ hs]; exact i.2⟩ : Fin n)
      = i := Fin.ext (by simp [Nat.mul_div_cancel_left _ hs])
  have e2 : (⟨s * i % s, Nat.mod_lt _ hs⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext (by simp)
  dsimp only
  rw [e1, e2]

theorem loadRecs_high {w s n : ℕ} (x : Fin n → Rec w s) (a : ℕ) (ha : s * n ≤ a) :
    loadRecs x a = Word.zero w := by
  unfold loadRecs; rw [dif_neg (by omega)]

theorem maxArity_mono {W : Type} {c : Circuit W} {K L : ℕ} (h : c.MaxArity K) (hKL : K ≤ L) :
    c.MaxArity L := fun g hg => (h g hg).trans hKL

theorem maxSample_mono {W : Type} {c : Circuit W} {K L : ℕ} (h : c.MaxSample K) (hKL : K ≤ L) :
    c.MaxSample L := fun g hg => (h g hg).trans hKL

section RD

variable (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s)

/-- Count the reals into cell `s n + n`. -/
abbrev rdC1 : Circuit (Word w) := cntC w s (s * n + n) mark hs n 0 (by simp)
/-- Sample the bit array `A` (at `s n, …, s n + n - 1`). -/
abbrev rdC2 : Circuit (Word w) := sampC w (s * n + n) (s * n) n 0 (by omega)
/-- Reset the counter. -/
abbrev rdC3 : Circuit (Word w) := [zeroGate w (s * n + n)]
/-- Preprocessing: count, sample, reset. -/
abbrev rdPre : Circuit (Word w) := rdC1 w s n mark hs ++ (rdC2 w s n ++ rdC3 w s n)

/-- The sampling part of a preprocessing tape. -/
def rdProj (t : (rdPre w s n mark hs).Tape) : (rdC2 w s n).Tape :=
  (tapeAppend (rdC2 w s n) (rdC3 w s n)
    (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).2).1

/-- The sampled bit array, for `r` reals. -/
def rdA (t : (rdPre w s n mark hs).Tape) (r : ℕ) : Fin n → Bool :=
  samp w (s * n + n) (s * n) n 0 (by omega) (rdProj w s n mark hs t) r

theorem run_rdPre (hn : n < 2 ^ w) (x : Fin n → Rec w s) (t : (rdPre w s n mark hs).Tape) :
    Circuit.run (rdPre w s n mark hs) t (loadRecs x) =
      loadRecsBits x (rdA w s n mark hs t (cnt fun i => mark (header hs (x i)))) := by
  set r := cnt fun i => mark (header hs (x i)) with hr
  have hrn : r ≤ n := cnt_le _
  unfold rdPre
  rw [run_append, run_append]
  set t1 := (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).1
  set t23 := (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).2
  set t2 := (tapeAppend (rdC2 w s n) (rdC3 w s n) t23).1
  set t3 := (tapeAppend (rdC2 w s n) (rdC3 w s n) t23).2
  have hC0 : (loadRecs x (s * n + n)).val = 0 := by
    rw [loadRecs_high x _ (by omega)]; rfl
  -- after counting
  have h1 : ∀ a, Circuit.run (rdC1 w s n mark hs) t1 (loadRecs x) a =
      if a = s * n + n then wnat w r else loadRecs x a := by
    intro a
    unfold rdC1
    rw [run_cntC w s _ mark hs n 0 _ t1 _ (by rw [hC0]; omega) a]
    split_ifs
    · congr 1
      rw [hC0, zero_add, hr, cnt_eq_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [zero_add, loadRecs_header hs x i]
    · rfl
  set mem1 := Circuit.run (rdC1 w s n mark hs) t1 (loadRecs x)
  have hmem1C : mem1 (s * n + n) = wnat w r := by rw [h1]; simp
  funext a
  show (zeroGate w (s * n + n)).apply (Circuit.run (rdC2 w s n) t2 mem1) t3.1 a = _
  rw [zeroGate_apply]
  unfold loadRecsBits
  by_cases haC : a = s * n + n
  · rw [if_pos haC, dif_neg (by omega), loadRecs_high x _ (by omega)]
  rw [if_neg haC]
  by_cases hab : s * n ≤ a ∧ a < s * n + n
  · rw [dif_pos hab]
    obtain ⟨i, rfl⟩ : ∃ i, a = s * n + 0 + i := ⟨a - s * n, by omega⟩
    have := run_sampC_bits w (s * n + n) (s * n) n 0 (by omega) t2 mem1 r (by omega) hmem1C
      ⟨i, by omega⟩
    simp only at this
    rw [this]
    unfold bitw rdA rdProj
    simp only [add_zero, Nat.add_sub_cancel_left]
    rfl
  · rw [dif_neg hab]
    rw [show Circuit.run (rdC2 w s n) t2 mem1 a = mem1 a from
      run_sampC_frame w (s * n + n) (s * n) n 0 (by omega) t2 mem1 a haC (by omega)]
    rw [h1, if_neg haC]

end RD

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.Relayout =====
section

/-! Adding a tag word to every record (stride `s → s+1`) and removing it again, in place. -/

namespace OptShuffleAux

open OblivCircuit Finset

theorem divmod {d q r : ℕ} (hr : r < d) : (d * q + r) / d = q ∧ (d * q + r) % d = r := by
  have hd : 0 < d := by omega
  exact (Nat.div_mod_unique hd).2 ⟨by ring, hr⟩

theorem loadRecs_apply {w s n : ℕ} (x : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    loadRecs x (s * i + j) = x i j := by
  have hs : 0 < s := by have := j.2; omega
  have h : s * i + j < s * n := by
    have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s i.2
    have := j.2; rw [Nat.mul_add] at *; omega
  obtain ⟨h1, h2⟩ := divmod (q := (i : ℕ)) j.2
  unfold loadRecs
  rw [dif_pos h]
  dsimp only
  congr 1
  · exact Fin.ext h1
  · exact Fin.ext h2

theorem mul_lt_of {s i n j : ℕ} (hi : i < n) (hj : j < s) : s * i + j < s * n := by
  have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi
  rw [Nat.mul_add] at this; omega

/-- Expansion copies, in decreasing order of the source address. -/
def expandPairs (s n : ℕ) : List CP :=
  (List.range (s * n)).reverse.map fun a => ⟨(a, a + a / s + 1), by show a ≠ a + a / s + 1; generalize a / s = q; omega⟩

/-- Compression copies, in increasing order of the destination address. -/
def compressPairs (s n : ℕ) : List CP :=
  (List.range (s * n)).map fun a => ⟨(a + a / s + 1, a), by show a + a / s + 1 ≠ a; generalize a / s = q; omega⟩

theorem expandPairs_safe (s n : ℕ) : Safe (expandPairs s n) := by
  unfold Safe expandPairs
  rw [List.pairwise_map, List.pairwise_reverse]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  have : a / s ≤ b / s := Nat.div_le_div_right hab.le
  show (b + b / s + 1 ≠ a + a / s + 1) ∧ (b + b / s + 1 ≠ a)
  generalize a / s = qa at *
  generalize b / s = qb at *
  constructor <;> omega

theorem compressPairs_safe (s n : ℕ) : Safe (compressPairs s n) := by
  unfold Safe compressPairs
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  show (a ≠ b) ∧ (a ≠ b + b / s + 1)
  generalize b / s = qb
  constructor <;> omega

theorem expandPairs_length (s n : ℕ) : (expandPairs s n).length = s * n := by
  simp [expandPairs]

theorem compressPairs_length (s n : ℕ) : (compressPairs s n).length = s * n := by
  simp [compressPairs]

/-- Tag writes: cell `(s+1) i` gets `tag i`. -/
def tagPairs {w : ℕ} (s n : ℕ) (tag : ℕ → Word w) : List (ℕ × Word w) :=
  (List.range n).map fun i => ((s + 1) * i, tag i)

theorem tagPairs_nodup {w : ℕ} (s n : ℕ) (tag : ℕ → Word w) :
    (tagPairs s n tag).Pairwise fun p q => p.1 ≠ q.1 := by
  unfold tagPairs
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  have : (s + 1) * a < (s + 1) * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  simp only; omega

/-- The tagged array: record `i` becomes `(tag i, x i)`. -/
def tagged {w s n : ℕ} (x : Fin n → Rec w s) (tag : ℕ → Word w) : Fin n → Rec w (s + 1) :=
  fun i => Fin.cons (tag i) (x i)

/-- Expansion followed by tagging. -/
abbrev expandC (w s n : ℕ) (tag : ℕ → Word w) : Circuit (Word w) :=
  copyC (expandPairs s n) ++ setC (tagPairs s n tag)

theorem expandC_cost (w s n : ℕ) (tag : ℕ → Word w) :
    (expandC w s n tag).cost = 2 * (s * n) + n := by
  rw [expandC, cost_append, copyC_cost, setC_cost, expandPairs_length]
  simp [tagPairs]

theorem expandC_arity (w s n : ℕ) (tag : ℕ → Word w) : (expandC w s n tag).MaxArity 2 :=
  maxArity_append (copyC_arity _) (maxArity_mono (setC_arity _) (by norm_num))

theorem expandC_det (w s n : ℕ) (tag : ℕ → Word w) : (expandC w s n tag).Deterministic := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [copyC_det _ g h, setC_det _ g h]

theorem run_expandC {w s n : ℕ} (hs : 0 < s) (tag : ℕ → Word w) (x : Fin n → Rec w s)
    (t : (expandC w s n tag).Tape) :
    Circuit.run (expandC w s n tag) t (loadRecs x) = loadRecs (tagged x tag) := by
  unfold expandC
  rw [run_append]
  set t1 := (tapeAppend (copyC (expandPairs s n)) (setC (tagPairs s n tag)) t).1
  set t2 := (tapeAppend (copyC (expandPairs s n)) (setC (tagPairs s n tag)) t).2
  set M1 := Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x)
  funext a
  by_cases hlt : a < (s + 1) * n
  · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < s + 1 ∧ a = (s + 1) * i + j :=
      ⟨a / (s + 1), a % (s + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod a (s + 1)).symm⟩
    have hi : i < n := by
      by_contra h
      have : (s + 1) * n ≤ (s + 1) * i := Nat.mul_le_mul_left _ (by omega)
      omega
    rcases j with _ | j'
    · -- tag cell
      have hmem : ((s + 1) * i, tag i) ∈ tagPairs s n tag := by
        simp only [tagPairs, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
      have h1 := run_setC_mem _ (tagPairs_nodup s n tag) t2
        (Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x)) _ hmem
      have h2 : loadRecs (tagged x tag) ((s + 1) * i) = tag i := by
        have := loadRecs_apply (tagged x tag) ⟨i, hi⟩ ⟨0, by omega⟩
        simpa [tagged] using this
      simp only [add_zero]
      rw [h2]
      exact h1
    · -- data cell: destination of source `s * i + j'`
      have hj' : j' < s := by omega
      have hnot : ∀ p ∈ tagPairs s n tag, p.1 ≠ (s + 1) * i + (j' + 1) := by
        intro p hp
        simp only [tagPairs, List.mem_map, List.mem_range] at hp
        obtain ⟨i', _, rfl⟩ := hp
        have h1 := (divmod (d := s + 1) (q := i') (r := 0) (by omega)).2
        have h2 := (divmod (d := s + 1) (q := i) (r := j' + 1) (by omega)).2
        intro h
        simp only at h
        rw [add_zero, h] at h1
        omega
      rw [run_setC_other _ t2 _ _ hnot]
      have hb : s * i + j' < s * n := mul_lt_of hi hj'
      have hbs : (s * i + j') / s = i := (divmod (d := s) (q := i) (r := j') hj').1
      have hmem : (⟨(s * i + j', s * i + j' + (s * i + j') / s + 1),
          by show s * i + j' ≠ s * i + j' + (s * i + j') / s + 1; generalize (s * i + j') / s = q; omega⟩ : CP)
            ∈ expandPairs s n := by
        simp only [expandPairs, List.mem_map, List.mem_reverse, List.mem_range]
        exact ⟨s * i + j', hb, rfl⟩
      have h1 := run_copyC_dst _ (expandPairs_safe s n) t1 (loadRecs x) _ hmem
      simp only at h1
      rw [hbs] at h1
      rw [show (s + 1) * i + (j' + 1) = s * i + j' + i + 1 by ring]
      refine Eq.trans h1 ?_
      have h2 := loadRecs_apply x ⟨i, hi⟩ ⟨j', hj'⟩
      have h3 := loadRecs_apply (tagged x tag) ⟨i, hi⟩ ⟨j' + 1, hj⟩
      simp only at h2 h3
      rw [h2, show s * i + j' + i + 1 = (s + 1) * i + (j' + 1) by ring, h3]
      simp only [tagged]
      rw [show (⟨j' + 1, hj⟩ : Fin (s + 1)) = Fin.succ ⟨j', hj'⟩ from rfl, Fin.cons_succ]
  · -- beyond the array
    have hz : loadRecs (tagged x tag) a = Word.zero w := loadRecs_high _ _ (by omega)
    rw [hz]
    have hnot : ∀ p ∈ tagPairs s n tag, p.1 ≠ a := by
      intro p hp
      simp only [tagPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i', hi', rfl⟩ := hp
      have : (s + 1) * (i' + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ hi'
      simp only; rw [Nat.mul_add] at this; omega
    rw [run_setC_other _ t2 M1 a hnot]
    have hnot2 : ∀ p ∈ expandPairs s n, p.1.2 ≠ a := by
      intro p hp
      simp only [expandPairs, List.mem_map, List.mem_reverse, List.mem_range] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      simp only
      have hbs : b / s < n := by
        rw [Nat.div_lt_iff_lt_mul hs]; rw [Nat.mul_comm]; exact hb
      have : b % s < s := Nat.mod_lt _ hs
      have e := Nat.div_add_mod b s
      have : (s + 1) * (b / s + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ hbs
      intro h
      rw [Nat.mul_add] at this
      have e2 : (s + 1) * (b / s) = s * (b / s) + b / s := by ring
      omega
    show Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x) a = _
    rw [run_copyC_other _ t1 _ a hnot2]
    exact loadRecs_high _ _ (by nlinarith)

/-- Compression: drop word `0` of every `(s+1)`-word record. -/
abbrev compressC (w s n : ℕ) : Circuit (Word w) := copyC (compressPairs s n)

theorem compressC_cost (w s n : ℕ) : (compressC w s n).cost = 2 * (s * n) := by
  rw [compressC, copyC_cost, compressPairs_length]

theorem readRecs_compressC {w s n : ℕ} (hs : 0 < s) (t : (compressC w s n).Tape)
    (M : ℕ → Word w) :
    readRecs w s n 0 (Circuit.run (compressC w s n) t M) =
      fun i j => readRecs w (s + 1) n 0 M i j.succ := by
  funext i j
  unfold readRecs
  set a := s * i + j
  have ha : a < s * n := mul_lt_of i.2 j.2
  have has : a / s = i := (divmod (d := s) (q := i) (r := j) j.2).1
  have hmem : (⟨(a + a / s + 1, a), by show a + a / s + 1 ≠ a; generalize a / s = q; omega⟩ : CP) ∈ compressPairs s n := by
    simp only [compressPairs, List.mem_map, List.mem_range]
    exact ⟨a, ha, rfl⟩
  have := run_copyC_dst _ (compressPairs_safe s n) t M _ hmem
  simp only at this
  rw [zero_add, this, has, zero_add, Fin.val_succ]
  congr 1
  simp only [a]; ring

end OptShuffleAux

end


-- ===== Solutions.OptShuffle.ORPLib =====
section

/-! Tools for the recursive perfect ORP: block copies, deterministic tapes, substitution of
independent components with equal laws. -/

namespace OptShuffleAux

open OblivCircuit Finset

/-! ## Block copies -/

/-- Copy cells `S, …, S+L-1` to `T, …, T+L-1` (`S < T`). -/
def copyBlock (S T L : ℕ) (h : S < T) : List CP :=
  (List.range L).map fun a => ⟨(S + a, T + a), by show S + a ≠ T + a; omega⟩

theorem copyBlock_safe (S T L : ℕ) (h : S < T) (hL : S + L ≤ T) : Safe (copyBlock S T L h) := by
  unfold Safe copyBlock
  rw [List.pairwise_map]
  have : (List.range L).Pairwise fun a b => a < b ∧ b < L := by
    have h1 := List.pairwise_lt_range (n := L)
    have h2 : ∀ b ∈ List.range L, b < L := fun b hb => List.mem_range.1 hb
    rw [List.pairwise_iff_get] at h1 ⊢
    intro i j hij
    exact ⟨h1 i j hij, h2 _ (List.get_mem _ _)⟩
  refine this.imp ?_
  rintro a b ⟨hab, hb⟩
  show T + a ≠ T + b ∧ T + a ≠ S + b
  omega

theorem copyBlock_length (S T L : ℕ) (h : S < T) : (copyBlock S T L h).length = L := by
  simp [copyBlock]

theorem run_copyBlock {W : Type} (S T L : ℕ) (h : S < T) (hL : S + L ≤ T)
    (t : (copyC (copyBlock S T L h) : Circuit W).Tape) (mem : ℕ → W) (a : ℕ) :
    Circuit.run (copyC (copyBlock S T L h)) t mem a =
      if T ≤ a ∧ a < T + L then mem (a - T + S) else mem a := by
  split_ifs with ha
  · have hmem : (⟨(S + (a - T), T + (a - T)), by show S + (a - T) ≠ T + (a - T); omega⟩ : CP) ∈
        copyBlock S T L h := by
      simp only [copyBlock, List.mem_map, List.mem_range]
      exact ⟨a - T, by omega, rfl⟩
    have := run_copyC_dst _ (copyBlock_safe S T L h hL) t mem _ hmem
    simp only at this
    rw [show T + (a - T) = a by omega] at this
    rw [this, Nat.add_comm]
  · apply run_copyC_other
    intro p hp
    simp only [copyBlock, List.mem_map, List.mem_range] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    show T + b ≠ a
    omega

/-! ## Deterministic tapes -/

/-- The tape of a deterministic circuit has exactly one element. -/
def uniqueTape {W : Type} : (c : Circuit W) → c.Deterministic → Unique c.Tape
  | [], _ => inferInstanceAs (Unique PUnit)
  | g :: c, h => by
      haveI := uniqueTape c (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
      have hg : g.m = 1 := h g List.mem_cons_self
      haveI : Unique (Fin g.m) :=
        ⟨⟨⟨0, g.m_pos⟩⟩, fun a => Fin.ext (by have := a.2; simp; omega)⟩
      exact (⟨⟨(default, default)⟩, fun p => Prod.ext (Unique.eq_default _) (Unique.eq_default _)⟩ :
        Unique (Fin g.m × Circuit.Tape c))

/-- Tape of `a ++ b` with `a` deterministic. -/
def tapeDropDet {W : Type} (a b : Circuit W) (h : a.Deterministic) :
    Circuit.Tape (a ++ b) ≃ b.Tape :=
  haveI := uniqueTape a h
  (tapeAppend a b).trans (Equiv.uniqueProd b.Tape a.Tape)

theorem tapeDropDet_apply {W : Type} (a b : Circuit W) (h : a.Deterministic)
    (t : Circuit.Tape (a ++ b)) : tapeDropDet a b h t = (tapeAppend a b t).2 := rfl

/-! ## Probability: substituting a component by one with the same law -/

theorem uprob_prod_fiber {T R Z : Type*} [Fintype T] [Fintype R] [Fintype Z] [DecidableEq Z]
    (f : T → Z) (E : Z → R → Prop) :
    uprob (fun q : T × R => E (f q.1) q.2) =
      ∑ z, uprob (fun t => f t = z) * uprob (fun r => E z r) := by
  classical
  simp only [uprob_eq]
  rw [card_eq_sum_card_fiberwise (f := fun q : T × R => f q.1) (t := univ) (by simp)]
  rw [Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  have : ((univ.filter fun q : T × R => E (f q.1) q.2).filter fun q => f q.1 = z) =
      (univ.filter fun t => f t = z) ×ˢ (univ.filter fun r => E z r) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h2 ▸ h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ h2, h1⟩
  rw [this, card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]

theorem uprob_subst {T P R Z : Type*} [Fintype T] [Fintype P] [Fintype R] [Fintype Z]
    [DecidableEq Z] (f : T → Z) (g : P → Z)
    (hfg : ∀ z, uprob (fun t => f t = z) = uprob (fun p => g p = z)) (E : Z → R → Prop) :
    uprob (fun q : T × R => E (f q.1) q.2) = uprob (fun q : P × R => E (g q.1) q.2) := by
  rw [uprob_prod_fiber, uprob_prod_fiber]
  exact sum_congr rfl fun z _ => by rw [hfg]

theorem prob_eq_uprob {W : Type} (c : Circuit W) (E : c.Tape → Prop) : c.prob E = uprob E := rfl

/-! ## Arrays -/

theorem readRecs_loadRecs {w s n : ℕ} (x : Fin n → Rec w s) : readRecs w s n 0 (loadRecs x) = x := by
  funext i j
  unfold readRecs
  rw [zero_add]
  exact loadRecs_apply x i j

theorem append_comp_blockPerm {α : Type*} {n₀ n₁ : ℕ} (x₀ : Fin n₀ → α) (x₁ : Fin n₁ → α)
    (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁)) :
    Fin.append (x₀ ∘ π₀) (x₁ ∘ π₁) = Fin.append x₀ x₁ ∘ OptShuffle.blockPerm π₀ π₁ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [blockPerm_castAdd]
  · simp [blockPerm_natAdd]

end OptShuffleAux

end


-- ===== Solutions.PerfORAM.WRecs =====
section

/-! # `writeRecs` algebra and the Kleisli form of randomized circuit runs -/

namespace PerfORAM

open OblivCircuit Circ

variable {w : ℕ}

theorem writeRecs_apply_in {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    writeRecs mem S y (S + s * i + j) = y i j := by
  have hj := j.2
  have hi := i.2
  have hlt : s * (i : ℕ) + j < s * n := by nlinarith
  unfold writeRecs
  rw [dif_pos (by omega)]
  have hs : 0 < s := by omega
  have e1 : (S + s * i + j - S) / s = i := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hj]; simp
  have e2 : (S + s * i + j - S) % s = j := by
    rw [show S + s * i + j - S = j + s * i by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have key : ∀ (p : Fin n) (q : Fin s), p = i → q = j → y p q = y i j := by
    rintro _ _ rfl rfl; rfl
  exact key _ _ (Fin.ext e1) (Fin.ext e2)

theorem writeRecs_apply_out {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) (a : ℕ)
    (h : a < S ∨ S + s * n ≤ a) : writeRecs mem S y a = mem a := by
  unfold writeRecs; rw [dif_neg (by omega)]

/-- Every address of the region is `S + s i + j`. -/
theorem region_cases {s n : ℕ} (S a : ℕ) (h : S ≤ a ∧ a < S + s * n) :
    ∃ (i : Fin n) (j : Fin s), a = S + s * i + j := by
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  refine ⟨⟨(a - S) / s, (Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; omega)⟩,
    ⟨(a - S) % s, Nat.mod_lt _ hs⟩, ?_⟩
  have := Nat.div_add_mod (a - S) s
  simp only; omega

theorem readRecs_writeRecs {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s) :
    readRecs w s n S (writeRecs mem S y) = y := by
  funext i j; exact writeRecs_apply_in mem S y i j

theorem writeRecs_writeRecs {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) (y y' : Fin n → Rec w s) :
    writeRecs (writeRecs mem S y) S y' = writeRecs mem S y' := by
  funext a; unfold writeRecs; split_ifs <;> rfl

theorem writeRecs_readRecs {s n : ℕ} (mem : ℕ → Word w) (S : ℕ) :
    writeRecs mem S (readRecs w s n S mem) = mem := by
  funext a
  by_cases h : S ≤ a ∧ a < S + s * n
  · obtain ⟨i, j, rfl⟩ := region_cases S a h
    rw [writeRecs_apply_in]; rfl
  · exact writeRecs_apply_out _ _ _ _ (by omega)

theorem writeRecs_ext {s n : ℕ} (m1 m2 : ℕ → Word w) (S : ℕ) (y : Fin n → Rec w s)
    (h : ∀ a, (a < S ∨ S + s * n ≤ a) → m1 a = m2 a) : writeRecs m1 S y = writeRecs m2 S y := by
  funext a
  by_cases h' : S ≤ a ∧ a < S + s * n
  · obtain ⟨i, j, rfl⟩ := region_cases S a h'
    rw [writeRecs_apply_in, writeRecs_apply_in]
  · rw [writeRecs_apply_out _ _ _ _ (by omega), writeRecs_apply_out _ _ _ _ (by omega)]
    exact h a (by omega)

theorem readRecs_left {s n₁ n₂ : ℕ} (mem : ℕ → Word w) (S : ℕ) :
    readRecs w s n₁ S mem = fun i => readRecs w s (n₁ + n₂) S mem (Fin.castAdd n₂ i) := rfl

theorem readRecs_right {s n₁ n₂ : ℕ} (mem : ℕ → Word w) (S : ℕ) :
    readRecs w s n₂ (S + s * n₁) mem = fun i => readRecs w s (n₁ + n₂) S mem (Fin.natAdd n₁ i) := by
  funext i j; simp only [readRecs, Fin.natAdd]; congr 1; ring

theorem writeRecs_left {s n₁ n₂ : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin (n₁ + n₂) → Rec w s)
    (z : Fin n₁ → Rec w s) :
    writeRecs (writeRecs mem S y) S z = writeRecs mem S (Fin.append z (fun i => y (Fin.natAdd n₁ i))) := by
  funext a
  by_cases h : S ≤ a ∧ a < S + s * (n₁ + n₂)
  · obtain ⟨i, j, rfl⟩ := region_cases S a h
    rw [writeRecs_apply_in]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, show S + s * ((Fin.castAdd n₂ i : Fin (n₁ + n₂)) : ℕ) + j = S + s * (i : ℕ) + j from rfl,
        writeRecs_apply_in]
    · rw [Fin.append_right, writeRecs_apply_out _ _ _ _ (by
        right; have := j.2; simp only [Fin.natAdd]; nlinarith), writeRecs_apply_in]
  · rw [writeRecs_apply_out _ _ _ _ (by rw [Nat.mul_add] at h; omega),
      writeRecs_apply_out _ _ _ _ (by omega), writeRecs_apply_out _ _ _ _ (by omega)]

theorem writeRecs_right {s n₁ n₂ : ℕ} (mem : ℕ → Word w) (S : ℕ) (y : Fin (n₁ + n₂) → Rec w s)
    (z : Fin n₂ → Rec w s) :
    writeRecs (writeRecs mem S y) (S + s * n₁) z =
      writeRecs mem S (Fin.append (fun i => y (Fin.castAdd n₂ i)) z) := by
  funext a
  by_cases h : S ≤ a ∧ a < S + s * (n₁ + n₂)
  · obtain ⟨i, j, rfl⟩ := region_cases S a h
    rw [writeRecs_apply_in]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, writeRecs_apply_out _ _ _ _ (by
        left; have := j.2; have := i.2; simp only [Fin.castAdd, Fin.val_castLE]; nlinarith),
        writeRecs_apply_in]
    · rw [Fin.append_right]
      have e : S + s * ((Fin.natAdd n₁ i : Fin (n₁ + n₂)) : ℕ) + j = S + s * n₁ + s * i + j := by
        simp only [Fin.natAdd]; ring
      rw [e, writeRecs_apply_in]
  · rw [writeRecs_apply_out _ _ _ _ (by rw [Nat.mul_add] at h; omega),
      writeRecs_apply_out _ _ _ _ (by omega), writeRecs_apply_out _ _ _ _ (by omega)]

/-! ### Kleisli form of a randomized circuit run -/

noncomputable def RunD {W : Type} (c : Circuit W) (mem : ℕ → W) : PMF (ℕ → W) :=
  (PMF.uniformOfFintype c.Tape).map fun t => Circuit.run c t mem

theorem uniform_prod_bind {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    PMF.uniformOfFintype (A × B) =
      (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply, tsum_fintype]
    simp [Ne.symm ha]
  · simp

theorem RunD_append {W : Type} (c₁ c₂ : Circuit W) (mem : ℕ → W) :
    RunD (c₁ ++ c₂) mem = (RunD c₁ mem).bind (RunD c₂) := by
  unfold RunD
  have : (fun t => Circuit.run (c₁ ++ c₂) t mem) =
      (fun p : c₁.Tape × c₂.Tape => Circuit.run c₂ p.2 (Circuit.run c₁ p.1 mem)) ∘ tapeAppend c₁ c₂ := by
    funext t; exact run_append c₁ c₂ t mem
  rw [this, map_uniform_equiv, uniform_prod_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext t₁
  rw [PMF.map_comp]; rfl

theorem RunD_det {W : Type} (c : Circuit W) (mem : ℕ → W) (m' : ℕ → W)
    (h : ∀ t, Circuit.run c t mem = m') : RunD c mem = PMF.pure m' := by
  unfold RunD
  have : (fun t => Circuit.run c t mem) = fun _ => m' := funext h
  rw [this]; exact PMF.map_const ..

end PerfORAM

end


-- ===== Solutions.PerfORAM.Phases =====
section

/-! # U2 building blocks in `RunD` form: in-place sort, cell passes, zeroing -/

namespace PerfORAM

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt Circ

variable {w : ℕ}

/-- In-place sort: the final memory is determined. -/
theorem RunD_sortS (s n d : ℕ) (hs : 0 < s) (key : Word w → ℕ) (mem : ℕ → Word w) :
    RunD (sortS s n d key) mem = PMF.pure (writeRecs mem d (readRecs w s n d mem ∘
      permOf (network n).comparators (fun i => key (header hs (readRecs w s n d mem i))))) :=
  RunD_det _ _ _ (fun t => (sortS_spec s n d hs key mem t).1)

/-- Footprint of the sort is the array itself. -/
theorem sortS_frame (s n d : ℕ) (hs : 0 < s) (key : Word w → ℕ) (mem : ℕ → Word w)
    (t : (sortS s n d key).Tape) (a : ℕ) (ha : a < d ∨ d + s * n ≤ a) :
    Circuit.run (sortS s n d key) t mem a = mem a := by
  rw [(sortS_spec s n d hs key mem t).1, writeRecs_apply_out _ _ _ _ ha]

/-- A simultaneous cell-update pass (targets distinct, never read). -/
theorem RunD_passC (gs : List (CG (Word w))) (hT : (gs.map CG.t).Nodup)
    (hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src) (mem : ℕ → Word w) :
    RunD (passC gs) mem = PMF.pure (runD (passC gs) mem) ∧
    (∀ a, a ∉ gs.map CG.t → runD (passC gs) mem a = mem a) ∧
    (∀ g ∈ gs, runD (passC gs) mem g.t = g.φ (mem g.t) (g.src.map mem)) :=
  ⟨RunD_det _ _ _ (fun t => run_eq_runD _ (det_passC gs) t mem), passC_spec gs hT hS mem⟩

/-- Zeroing a window. -/
theorem RunD_fillC (lo len : ℕ) (z : Word w) (mem : ℕ → Word w) :
    RunD (fillC lo len z) mem = PMF.pure (fun a => if lo ≤ a ∧ a < lo + len then z else mem a) :=
  RunD_det _ _ _ (fun t => run_fillC lo z len t mem)

/-- Sequencing a deterministic phase before a randomized one. -/
theorem RunD_det_then {W : Type} (c₁ c₂ : Circuit W) (mem m₁ : ℕ → W) (h : RunD c₁ mem = PMF.pure m₁) :
    RunD (c₁ ++ c₂) mem = RunD c₂ m₁ := by
  rw [RunD_append, h, PMF.pure_bind]

end PerfORAM

end


-- ===== Solutions.PerfORAM.Xform =====
section

set_option autoImplicit false

/-! # PerfORAM.Xform — record transforms between disjoint regions (U2 tool)

`xformC s s' wd n X Y f`: for every `i < n`, the `s'`-word record `Y[i]` is overwritten by
`f i (X[i], X[i+1], …, X[i+wd-1])` (window of `wd` source records of `s` words). One cell gate per
target word; deterministic; the source region must not meet the target region. -/

namespace PerfORAM

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt Circ

variable {w : ℕ}

/-- The `s`-word record at address `a`. -/
def rdRec (s : ℕ) (mem : ℕ → Word w) (a : ℕ) : Rec w s := fun k => mem (a + k)

/-- Window of `wd` records starting at record `i` of region `X`. -/
def win (s wd X : ℕ) (mem : ℕ → Word w) (i : ℕ) : Fin wd → Rec w s := fun t => rdRec s mem (X + s * i + s * t)

def xg (s s' wd X Y : ℕ) (f : ℕ → (Fin wd → Rec w s) → Rec w s') (hs' : 0 < s') (r : ℕ) : CG (Word w) where
  t := Y + r
  src := (List.range (wd * s)).map fun k => X + s * (r / s') + k
  φ := fun _ l => f (r / s') (fun t k => l.getD (s * t + k) (Word.zero w)) ⟨r % s', Nat.mod_lt _ hs'⟩

noncomputable def xformC (s s' wd n X Y : ℕ) (f : ℕ → (Fin wd → Rec w s) → Rec w s') (hs' : 0 < s') :
    Circuit (Word w) :=
  passC ((List.range (n * s')).map (xg s s' wd X Y f hs'))

theorem getD_src (s wd X b : ℕ) (mem : ℕ → Word w) (t : Fin wd) (k : Fin s) :
    (((List.range (wd * s)).map fun k => X + b + k).map mem).getD (s * t + k) (Word.zero w) =
      mem (X + b + (s * t + k)) := by
  have ht := t.2; have hk := k.2
  have hlt : s * (t : ℕ) + k < wd * s := by nlinarith
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hlt]
  rfl

theorem runD_xformC (s s' wd n X Y : ℕ) (f : ℕ → (Fin wd → Rec w s) → Rec w s') (hs' : 0 < s')
    (hdisj : X + s * (n + wd) ≤ Y ∨ Y + s' * n ≤ X) (mem : ℕ → Word w) :
    runD (xformC s s' wd n X Y f hs') mem =
      writeRecs mem Y (fun i : Fin n => f i (win s wd X mem i)) := by
  have hsrc : ∀ r r', r < n * s' → r' < n * s' → (xg s s' wd X Y f hs' r).t ∉ (xg s s' wd X Y f hs' r').src := by
    intro r r' hr hr' hm
    simp only [xg, List.mem_map, List.mem_range] at hm
    obtain ⟨k, hk, he⟩ := hm
    have h1 : r' / s' < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr')
    have h2 : s * (r' / s') + k < s * (n + wd) := by
      have : s * (r' / s') + s * wd ≤ s * (n + wd) := by rw [mul_add]; gcongr
      have : k < s * wd := by rw [mul_comm]; exact hk
      omega
    have h3 : r < s' * n := by rw [mul_comm]; exact hr
    omega
  have hinj : ∀ r r', r < n * s' → r' < n * s' → (xg s s' wd X Y f hs' r).t = (xg s s' wd X Y f hs' r').t → r = r' := by
    intro r r' _ _ h; simp only [xg] at h; omega
  obtain ⟨hin, hout⟩ := pass_range (n * s') (xg s s' wd X Y f hs') hinj hsrc mem
  unfold xformC
  funext a
  by_cases ha : Y ≤ a ∧ a < Y + s' * n
  · obtain ⟨i, j, rfl⟩ : ∃ (i : Fin n) (j : Fin s'), a = Y + s' * i + j := by
      refine ⟨⟨(a - Y) / s', Nat.div_lt_of_lt_mul (by omega)⟩, ⟨(a - Y) % s', Nat.mod_lt _ hs'⟩, ?_⟩
      have := Nat.div_add_mod (a - Y) s'
      simp only; omega
    rw [writeRecs_apply_in]
    have hi := i.2; have hj := j.2
    have hr : s' * i + j < n * s' := by nlinarith
    have := hin _ hr
    simp only [xg] at this
    rw [show Y + (s' * (i : ℕ) + j) = Y + s' * i + j by ring] at this
    rw [this]
    have hd : (s' * (i : ℕ) + j) / s' = i := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs', Nat.div_eq_of_lt hj, zero_add]
    have hm : (s' * (i : ℕ) + j) % s' = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    simp only [hd, hm]
    congr 1
    funext t k
    rw [getD_src s wd X (s * i) mem t k]
    simp only [win, rdRec]; congr 1; ring
  · rw [hout a, writeRecs_apply_out]
    · omega
    · intro r hr; simp only [xg]; intro h; apply ha; constructor <;> nlinarith

theorem det_xformC (s s' wd n X Y : ℕ) (f : ℕ → (Fin wd → Rec w s) → Rec w s') (hs' : 0 < s') :
    (xformC s s' wd n X Y f hs').Deterministic := det_passC _

theorem RunD_xformC (s s' wd n X Y : ℕ) (f : ℕ → (Fin wd → Rec w s) → Rec w s') (hs' : 0 < s')
    (hdisj : X + s * (n + wd) ≤ Y ∨ Y + s' * n ≤ X) (mem : ℕ → Word w) :
    RunD (xformC s s' wd n X Y f hs') mem = PMF.pure (writeRecs mem Y (fun i : Fin n => f i (win s wd X mem i))) :=
  RunD_det _ _ _ (fun t => by rw [run_eq_runD _ (det_xformC s s' wd n X Y f hs') t mem, runD_xformC _ _ _ _ _ _ _ _ hdisj])

theorem arity_xformC (s s' wd n X Y : ℕ) (f : ℕ → (Fin wd → Rec w s) → Rec w s') (hs' : 0 < s') :
    (xformC s s' wd n X Y f hs').MaxArity (wd * s + 1) :=
  arity_passC _ fun g hg => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [xg]

theorem cost_xformC (s s' wd n X Y : ℕ) (f : ℕ → (Fin wd → Rec w s) → Rec w s') (hs' : 0 < s') :
    (xformC s s' wd n X Y f hs').cost ≤ n * s' * (wd * s + 1) := by
  have := cost_passC ((List.range (n * s')).map (xg s s' wd X Y f hs')) (B := wd * s + 1)
    (fun g hg => by obtain ⟨r, _, rfl⟩ := List.mem_map.1 hg; simp [xg])
  simpa [xformC] using this

end PerfORAM

end


-- ===== Solutions.PerfORAM.MarkPass =====
section

/-! # Exact sampling of a balanced mark vector (sequential sampling)

Gate for record `i` (with `k+1` records left): touches the counter cell `Z` and the header
cell `S + s i`, draws `ρ ∈ Fin (k+1)`, marks the record iff `ρ + c < n₁` (`c` = counter),
and adds the mark to the counter. The mark vector is uniform among vectors with exactly
`n₁ - c` marks (fibre size `r! (k-r)!`). -/

namespace PerfORAM.MP

open OblivCircuit Finset PerfORAM.Circ

variable {w : ℕ}

def wn (w a : ℕ) : Word w := ⟨a % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
def bw (w : ℕ) (b : Bool) : Word w := wn w (if b then 1 else 0)

def markGate (s S Z n1 i k : ℕ) (hZ : Z < S) : Gate (Word w) where
  k := 2
  addr := ![Z, S + s * i]
  addr_inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all <;> omega
  m := k + 1
  m_pos := Nat.succ_pos k
  f v ρ := ![wn w ((v 0).val + if ρ.val + (v 0).val < n1 then 1 else 0),
    bw w (decide (ρ.val + (v 0).val < n1))]

/-- Gates for records `i, …, i+k-1`. -/
def markL (s S Z n1 : ℕ) (hZ : Z < S) : ℕ → ℕ → Circuit (Word w)
  | _, 0 => []
  | i, k + 1 => markGate s S Z n1 i k hZ :: markL s S Z n1 hZ (i + 1) k

/-- The mark vector produced by a tape, from counter value `c`. -/
def bitsV (s S Z n1 : ℕ) (hZ : Z < S) : (i k c : ℕ) → (markL (w := w) s S Z n1 hZ i k).Tape → Fin k → Bool
  | _, 0, _, _ => Fin.elim0
  | i, k + 1, c, t => Fin.cons (decide (t.1.val + c < n1))
      (bitsV s S Z n1 hZ (i + 1) k (c + if t.1.val + c < n1 then 1 else 0) t.2)

def cntT {k : ℕ} (B : Fin k → Bool) : ℕ := #{j | B j = true}

theorem cntT_cons {k : ℕ} (b : Bool) (B : Fin k → Bool) :
    cntT (Fin.cons b B : Fin (k + 1) → Bool) = (if b then 1 else 0) + cntT B := by
  unfold cntT
  rw [Fin.card_filter_univ_succ']
  simp

theorem cons_eq_iff {k : ℕ} (b : Bool) (B C : Fin (k + 1) → Bool) (B' : Fin k → Bool)
    (hC : C = Fin.cons b B') : C = B ↔ b = B 0 ∧ B' = Fin.tail B := by
  subst hC
  constructor
  · rintro rfl; simp [Fin.tail]
  · rintro ⟨h1, h2⟩; rw [h1, h2, Fin.cons_self_tail]

/-- **Fibre count.** -/
theorem fib (s S Z n1 : ℕ) (hZ : Z < S) : ∀ (k i c : ℕ), n1 - c ≤ k → ∀ B : Fin k → Bool,
    #{t | bitsV (w := w) s S Z n1 hZ i k c t = B} =
      if cntT B = n1 - c then (n1 - c).factorial * (k - (n1 - c)).factorial else 0
  | 0, i, c, hk, B => by
    have hB : cntT B = 0 := by simp [cntT]
    have : n1 - c = 0 := by omega
    rw [hB, this, if_pos rfl]
    simp only [Nat.factorial_zero, Nat.sub_zero, mul_one]
    rw [Finset.card_eq_one]
    refine ⟨PUnit.unit, ?_⟩
    ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; show (t : PUnit) ∈ ({PUnit.unit} : Finset PUnit); exact Finset.mem_singleton.2 rfl
    · intro _; funext j; exact j.elim0
  | k + 1, i, c, hk, B => by
    classical
    set r := n1 - c with hr
    have hsplit : #{t | bitsV (w := w) s S Z n1 hZ i (k + 1) c t = B} =
        #{ρ : Fin (k + 1) | decide (ρ.val + c < n1) = B 0} *
        #{t | bitsV (w := w) s S Z n1 hZ (i + 1) k (c + if B 0 then 1 else 0) t = Fin.tail B} := by
      rw [← Finset.card_product]
      apply Finset.card_bij (fun t _ => (t.1, t.2))
      · intro t ht
        simp only [mem_filter, mem_univ, true_and] at ht
        change Fin.cons _ _ = B at ht
        rw [cons_eq_iff _ _ _ _ rfl] at ht
        refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨mem_univ _, ht.1⟩,
          Finset.mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        have e : (if t.1.val + c < n1 then 1 else 0) = (if B 0 then 1 else 0) := by
          rw [← ht.1]; simp
        rw [← e]; exact ht.2
      · intro a _ b _ h; exact h
      · intro p hp
        simp only [mem_product, mem_filter, mem_univ, true_and] at hp
        refine ⟨((p.1 : Fin (markGate (w := w) s S Z n1 i k hZ).m), p.2), ?_, rfl⟩
        apply Finset.mem_filter.2; refine ⟨mem_univ _, ?_⟩
        show Fin.cons _ _ = B
        rw [cons_eq_iff _ _ _ _ rfl]
        refine ⟨hp.1, ?_⟩
        have e : (if p.1.val + c < n1 then 1 else 0) = (if B 0 then 1 else 0) := by
          rw [← hp.1]; simp
        rw [e]; exact hp.2
    rw [hsplit]
    have hBc : cntT B = (if B 0 then 1 else 0) + cntT (Fin.tail B) := by
      conv_lhs => rw [← Fin.cons_self_tail B]
      exact cntT_cons _ _
    have hlt : #{ρ : Fin (k + 1) | ρ.val < r} = r := by
      have := Fin.card_filter_val_lt (n := k + 1) (m := r)
      rw [this]; omega
    cases hb : B 0
    · -- not marked
      have hcnt : #{ρ : Fin (k + 1) | decide (ρ.val + c < n1) = false} = k + 1 - r := by
        have e : ∀ ρ : Fin (k + 1), (decide (ρ.val + c < n1) = false) ↔ ¬ (ρ.val < r) := by
          intro ρ; simp only [decide_eq_false_iff_not]; omega
        simp_rw [e]
        rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hlt]
        simp
      rw [hcnt]
      simp only [hb, if_false, Bool.false_eq_true, Nat.add_zero, zero_add] at hBc ⊢
      by_cases hrk : r = k + 1
      · rw [hrk, Nat.sub_self, zero_mul]
        split_ifs with h
        · exfalso
          have : cntT (Fin.tail B) ≤ k := by
            unfold cntT; exact (Finset.card_filter_le _ _).trans (by simp)
          omega
        · rfl
      · rw [fib s S Z n1 hZ k (i + 1) c (by omega) (Fin.tail B), hBc]
        split_ifs with h
        · have e1 : k + 1 - r = (k - r) + 1 := by omega
          simp only [← hr, e1, Nat.sub_zero, Nat.factorial_succ]; ring
        · simp
    · -- marked
      have hcnt : #{ρ : Fin (k + 1) | decide (ρ.val + c < n1) = true} = r := by
        have e : ∀ ρ : Fin (k + 1), (decide (ρ.val + c < n1) = true) ↔ ρ.val < r := by
          intro ρ; simp only [decide_eq_true_eq]; omega
        simp_rw [e]; exact hlt
      rw [hcnt]
      simp only [hb, if_true] at hBc ⊢
      by_cases hr0 : r = 0
      · rw [hr0, zero_mul]; split_ifs with h
        · omega
        · rfl
      · have hr' : n1 - (c + 1) = r - 1 := by omega
        rw [fib s S Z n1 hZ k (i + 1) (c + 1) (by omega) (Fin.tail B), hr', hBc]
        split_ifs with h1 h2 h2
        · rw [show k - (r - 1) = k + 1 - r by omega]
          conv_rhs => rw [show r = (r - 1) + 1 by omega, Nat.factorial_succ]
          rw [show r - 1 + 1 = r by omega]; ring
        · omega
        · omega
        · simp


/-- **The mark vector is uniform among vectors with `n₁ - c` marks.** -/
theorem bits_uniform (s S Z n1 : ℕ) (hZ : Z < S) (k i c : ℕ) (hk : n1 - c ≤ k)
    (hne : (univ.filter fun B : Fin k → Bool => cntT B = n1 - c).Nonempty) :
    (PMF.uniformOfFintype (markL (w := w) s S Z n1 hZ i k).Tape).map (bitsV s S Z n1 hZ i k c) =
      PMF.uniformOfFinset _ hne := by
  classical
  have := map_uniform_const_fiber (Finset.univ : Finset (markL (w := w) s S Z n1 hZ i k).Tape)
    Finset.univ_nonempty (bitsV s S Z n1 hZ i k c) _ hne
    ((n1 - c).factorial * (k - (n1 - c)).factorial) ?_ ?_
  · exact this
  · intro t _
    simp only [mem_filter, mem_univ, true_and]
    by_contra h
    have h0 := fib (w := w) s S Z n1 hZ k i c hk (bitsV s S Z n1 hZ i k c t)
    rw [if_neg h] at h0
    have : t ∈ (univ.filter fun t' => bitsV s S Z n1 hZ i k c t' = bitsV s S Z n1 hZ i k c t) := by simp
    rw [Finset.card_eq_zero.1 h0] at this; simp at this
  · intro B hB
    simp only [mem_filter, mem_univ, true_and] at hB
    rw [fib s S Z n1 hZ k i c hk B, if_pos hB]

theorem nonempty_balanced (k r : ℕ) (h : r ≤ k) :
    (univ.filter fun B : Fin k → Bool => cntT B = r).Nonempty := by
  refine ⟨fun j => decide (j.val < r), ?_⟩
  refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
  unfold cntT; simp only [decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]; omega

/-- Memory after the gates for records `i … i+k-1`: counter `v`, headers set from `B`. -/
def postM (mem : ℕ → Word w) (S s i k Z : ℕ) (B : Fin k → Bool) (v : Word w) : ℕ → Word w :=
  fun a => if a = Z then v else
    if h : S ≤ a ∧ (a - S) % s = 0 ∧ i ≤ (a - S) / s ∧ (a - S) / s < i + k then
      bw w (B ⟨(a - S) / s - i, by omega⟩) else mem a

theorem markGate_apply (s S Z n1 i k : ℕ) (hZ : Z < S) (mem : ℕ → Word w)
    (ρ : Fin (markGate (w := w) s S Z n1 i k hZ).m) :
    (markGate s S Z n1 i k hZ).apply mem ρ = fun a =>
      if a = Z then wn w ((mem Z).val + if ρ.val + (mem Z).val < n1 then 1 else 0)
      else if a = S + s * i then bw w (decide (ρ.val + (mem Z).val < n1)) else mem a := by
  funext a
  by_cases h0 : a = Z
  · rw [if_pos h0, h0]
    exact gate_apply_addr (markGate s S Z n1 i k hZ) mem ρ ⟨0, by simp [markGate]⟩
  rw [if_neg h0]
  by_cases h1 : a = S + s * i
  · rw [if_pos h1, h1]
    exact gate_apply_addr (markGate s S Z n1 i k hZ) mem ρ ⟨1, by simp [markGate]⟩
  rw [if_neg h1]
  apply gate_apply_of_not_mem
  intro j hj
  fin_cases j
  · exact h0 hj.symm
  · exact h1 hj.symm

theorem wn_val {a : ℕ} (h : a < 2 ^ w) : (wn w a).val = a := Nat.mod_eq_of_lt h

/-- **Semantics of the mark gates.** -/
theorem run_markL (s S Z n1 : ℕ) (hs : 0 < s) (hZ : Z < S) : ∀ (k i : ℕ)
    (t : (markL (w := w) s S Z n1 hZ i k).Tape) (mem : ℕ → Word w),
    (mem Z).val + k < 2 ^ w →
    Circuit.run (markL s S Z n1 hZ i k) t mem =
      postM mem S s i k Z (bitsV s S Z n1 hZ i k (mem Z).val t)
        (wn w ((mem Z).val + cntT (bitsV s S Z n1 hZ i k (mem Z).val t)))
  | 0, i, t, mem, hk => by
    funext a
    simp only [postM, cntT]
    show mem a = _
    split_ifs with h1 h2
    · subst h1
      simp only [univ_eq_empty, filter_empty, card_empty, Nat.add_zero]
      exact (Fin.ext (wn_val (by omega))).symm
    · omega
    · rfl
  | k + 1, i, t, mem, hk => by
    obtain ⟨ρ, t⟩ := t
    show Circuit.run (markL s S Z n1 hZ (i + 1) k) t ((markGate s S Z n1 i k hZ).apply mem ρ) = _
    set b := decide (ρ.val + (mem Z).val < n1) with hb
    set mem' := (markGate (w := w) s S Z n1 i k hZ).apply mem ρ with hmem'
    have hZ' : mem' Z = wn w ((mem Z).val + if ρ.val + (mem Z).val < n1 then 1 else 0) := by
      rw [hmem', markGate_apply]; simp
    have hZv : (mem' Z).val = (mem Z).val + if ρ.val + (mem Z).val < n1 then 1 else 0 := by
      rw [hZ', wn_val]; split_ifs <;> omega
    rw [run_markL s S Z n1 hs hZ k (i + 1) t mem' (by rw [hZv]; split_ifs <;> omega), hZv]
    have hbits : bitsV (w := w) s S Z n1 hZ i (k + 1) (mem Z).val (ρ, t) =
        Fin.cons b (bitsV s S Z n1 hZ (i + 1) k
          ((mem Z).val + if ρ.val + (mem Z).val < n1 then 1 else 0) t) := rfl
    rw [hbits, cntT_cons]
    funext a
    unfold postM
    by_cases haZ : a = Z
    · rw [if_pos haZ, if_pos haZ]
      congr 1
      simp only [hb, decide_eq_true_eq]; split_ifs <;> omega
    rw [if_neg haZ, if_neg haZ]
    by_cases hai : a = S + s * i
    · subst hai
      have e1 : (S + s * i - S) % s = 0 := by simp
      have e2 : (S + s * i - S) / s = i := by simp [Nat.mul_div_cancel_left _ hs]
      rw [dif_neg (by omega), dif_pos (by omega), hmem', markGate_apply]
      simp only [if_neg (show S + s * i ≠ Z by omega), if_true]
      congr 1
      simp only [e2, Nat.sub_self]
      rfl
    · have hq : (a - S) % s = 0 → S ≤ a → (a - S) / s ≠ i := by
        intro h1 h2 h3
        apply hai
        have := Nat.div_add_mod (a - S) s
        rw [h1, h3] at this; omega
      by_cases hc : S ≤ a ∧ (a - S) % s = 0 ∧ i + 1 ≤ (a - S) / s ∧ (a - S) / s < i + 1 + k
      · rw [dif_pos hc, dif_pos (by omega)]
        congr 1
        have : (⟨(a - S) / s - i, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨(a - S) / s - (i + 1), by omega⟩ := by
          ext; simp; omega
        rw [this, Fin.cons_succ]
      · rw [dif_neg hc, dif_neg (by
          rintro ⟨h1, h2, h3, h4⟩
          have := hq h2 h1
          exact hc ⟨h1, h2, by omega, by omega⟩)]
        rw [hmem', markGate_apply]
        simp only [if_neg haZ, if_neg hai]

end PerfORAM.MP

end


-- ===== Solutions.PerfORAM.ORPBComb =====
section

/-! # Combinatorics of the bisection ORP -/

namespace PerfORAM.MP

open OblivCircuit Finset OptShuffleAux

variable {w : ℕ}

/-- A prefix-closed mark vector with `r` marks is `i ↦ (i < r)`. -/
theorem prefix_marks {n r : ℕ} (P : Fin n → Bool) (hP : ∀ i j : Fin n, i ≤ j → P j = true → P i = true)
    (hc : cntT P = r) (i : Fin n) : P i = decide (i.val < r) := by
  unfold cntT at hc
  by_cases hi : P i = true
  · rw [hi]; symm; rw [decide_eq_true_eq]
    have : (Finset.Iic i) ⊆ univ.filter (fun j => P j = true) := by
      intro j hj; simp only [mem_filter, mem_univ, true_and]; exact hP j i (Finset.mem_Iic.1 hj) hi
    have h1 := Finset.card_le_card this
    rw [Fin.card_Iic] at h1; omega
  · simp only [Bool.not_eq_true] at hi
    rw [hi]; symm; rw [decide_eq_false_iff_not]
    intro hlt
    have : univ.filter (fun j => P j = true) ⊆ Finset.Iio i := by
      intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hji; push_neg at hji
      have := hP i j hji hj; rw [hi] at this; exact Bool.false_ne_true this
    have h1 := Finset.card_le_card this
    rw [Fin.card_Iio] at h1; omega

theorem card_markL_tape (s S Z n1 : ℕ) (hZ : Z < S) : ∀ (k i : ℕ),
    Fintype.card (markL (w := w) s S Z n1 hZ i k).Tape = k.factorial
  | 0, i => rfl
  | k + 1, i => by
    show Fintype.card (Fin (k + 1) × (markL (w := w) s S Z n1 hZ (i + 1) k).Tape) = _
    rw [Fintype.card_prod, Fintype.card_fin, card_markL_tape s S Z n1 hZ k (i + 1), Nat.factorial_succ]

/-- `#balanced · r! (k-r)! = k!`. -/
theorem card_balanced (k r : ℕ) (h : r ≤ k) :
    (univ.filter fun B : Fin k → Bool => cntT B = r).card * (r.factorial * (k - r).factorial) =
      k.factorial := by
  classical
  have hZ : 0 < 1 := Nat.one_pos
  have hfib := fib (w := 0) 0 1 0 r hZ k 0 0 (by omega)
  have hcard := card_markL_tape (w := 0) 0 1 0 r hZ k 0
  rw [← hcard, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f := bitsV (w := 0) 0 1 0 r hZ 0 k 0)
    (t := univ) (fun _ _ => mem_univ _)]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun B : Fin k → Bool => cntT B = r)]
  rw [Finset.sum_eq_zero (s := univ.filter fun B => ¬ cntT B = r) (fun B hB => by
    simp only [mem_filter, mem_univ, true_and] at hB
    have := hfib B; simp only [Nat.sub_zero] at this; rw [this, if_neg hB])]
  rw [Finset.sum_congr rfl (g := fun _ => r.factorial * (k - r).factorial) (fun B hB => by
    simp only [mem_filter, mem_univ, true_and] at hB
    have := hfib B; simp only [Nat.sub_zero] at this; rw [this, if_pos hB])]
  simp

/-- **The bisection law.** -/
theorem bisect_uniform (n₁ n₂ : ℕ) (σ : (Fin (n₁ + n₂) → Bool) → Equiv.Perm (Fin (n₁ + n₂)))
    (hσ : ∀ A : Fin (n₁ + n₂) → Bool, cntT A = n₁ → ∀ i, A (σ A i) = decide (i.val < n₁))
    (hne : (univ.filter fun B : Fin (n₁ + n₂) → Bool => cntT B = n₁).Nonempty) :
    (PMF.uniformOfFinset _ hne).bind (fun A => (PMF.uniformOfFintype (Equiv.Perm (Fin n₁))).bind
      fun π₁ => (PMF.uniformOfFintype (Equiv.Perm (Fin n₂))).map fun π₂ =>
        σ A * OptShuffle.blockPerm π₁ π₂) =
      PMF.uniformOfFintype (Equiv.Perm (Fin (n₁ + n₂))) := by
  classical
  set bal := univ.filter fun B : Fin (n₁ + n₂) → Bool => cntT B = n₁
  let G : (Fin (n₁ + n₂) → Bool) × (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)) → Equiv.Perm (Fin (n₁ + n₂)) :=
    fun x => σ x.1 * OptShuffle.blockPerm x.2.1 x.2.2
  have hU : (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂))).Nonempty := univ_nonempty
  have hSx : (bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))).Nonempty := hne.product hU
  have hlhs : (PMF.uniformOfFinset _ hne).bind (fun A => (PMF.uniformOfFintype (Equiv.Perm (Fin n₁))).bind
      fun π₁ => (PMF.uniformOfFintype (Equiv.Perm (Fin n₂))).map fun π₂ =>
        σ A * OptShuffle.blockPerm π₁ π₂) = (PMF.uniformOfFinset _ hSx).map G := by
    rw [uniform_product bal univ hne hU, PMF.map_bind]
    congr 1; funext A
    have e2 : PMF.uniformOfFinset (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂))) hU =
        PMF.uniformOfFintype _ := rfl
    rw [PMF.map_comp, e2, PerfORAM.uniform_prod_bind, PMF.map_bind]
    congr 1; funext π₁; rw [PMF.map_comp]; rfl
  rw [hlhs]
  -- A is determined by G
  have hA : ∀ x ∈ bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂))),
      ∀ j, x.1 j = decide (((G x).symm j).val < n₁) := by
    intro x hx j
    simp only [mem_product, bal, mem_filter, mem_univ, true_and, and_true] at hx
    obtain ⟨i, rfl⟩ := (G x).surjective j
    rw [Equiv.symm_apply_apply]
    show x.1 (σ x.1 (OptShuffle.blockPerm x.2.1 x.2.2 i)) = _
    rw [hσ x.1 hx]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [blockPerm_castAdd]; simp [Fin.castAdd]
    · rw [blockPerm_natAdd]; simp [Fin.natAdd]
  have hinj : Set.InjOn G ↑(bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))) := by
    intro x hx y hy hxy
    have e1 : x.1 = y.1 := by
      funext j; rw [hA x hx j, hA y hy j, hxy]
    have e2 : OptShuffle.blockPerm x.2.1 x.2.2 = OptShuffle.blockPerm y.2.1 y.2.2 := by
      have : σ x.1 * OptShuffle.blockPerm x.2.1 x.2.2 = σ x.1 * OptShuffle.blockPerm y.2.1 y.2.2 := by
        have h' := hxy; simp only [G] at h'; rw [h', e1]
      exact mul_left_cancel this
    have e3 : x.2.1 = y.2.1 := by
      ext i
      have := congrArg (fun p => (p (Fin.castAdd n₂ i) : ℕ)) e2
      simpa [blockPerm_castAdd] using this
    have e4 : x.2.2 = y.2.2 := by
      ext i
      have := congrArg (fun p => (p (Fin.natAdd n₁ i) : ℕ)) e2
      simpa [blockPerm_natAdd] using this
    exact Prod.ext e1 (Prod.ext e3 e4)
  have hcardSx : (bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))).card =
      Fintype.card (Equiv.Perm (Fin (n₁ + n₂))) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have := card_balanced (n₁ + n₂) n₁ (by omega)
    rw [show n₁ + n₂ - n₁ = n₂ by omega] at this
    rw [← this]
  have himage : (bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))).image G = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hcardSx]
  have := map_uniform_const_fiber _ hSx G (univ : Finset (Equiv.Perm (Fin (n₁ + n₂)))) univ_nonempty 1
    (fun _ _ => mem_univ _) (by
      intro π _
      rw [Finset.card_eq_one]
      have hπ : π ∈ (bal ×ˢ (univ : Finset (Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂)))).image G := by
        rw [himage]; exact mem_univ _
      obtain ⟨x, hx, hGx⟩ := Finset.mem_image.1 hπ
      refine ⟨x, ?_⟩
      ext y
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hy, hGy⟩; exact hinj hy hx (hGy.trans hGx.symm)
      · rintro rfl; exact ⟨hx, hGx⟩)
  exact this

end PerfORAM.MP

end


-- ===== Solutions.PerfORAM.CompactPh =====
section

/-! # Tight compaction as a placed phase with a fixed, linear scratch window

From the statement of the accepted `OptCompact.tight_compaction` (hypothesis `CompactStmt`):
a circuit acting on the records at `[S, S + s n)` whose scratch is the window
`[Q, Q + 2^1000 s n)` (anywhere, disjoint from the array), zero before and after. -/

namespace PerfORAM

open OblivCircuit Circ

/-- The statement of `OptCompact.tight_compaction`, verbatim. -/
def CompactStmt : Prop := ∀ (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w),
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * s * n ∧
      ∃ σ : (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (t : c.Tape),
        readRecs w s n 0 (c.run t (loadRecs x)) = x ∘ σ (fun i => mark (OptCompact.header hs (x i))) ∧
        OptCompact.IsTightCompaction (fun r => mark (OptCompact.header hs r)) x
          (readRecs w s n 0 (c.run t (loadRecs x)))

/-- Placement map: array `[0, m)` to `[S, S + m)`, scratch `[m, m + B)` to `[Q, Q + B)`. -/
def placeMap (m B S Q : ℕ) (a : ℕ) : ℕ :=
  if a < m then S + a else if a < m + B then Q + (a - m) else S + Q + m + B + a

theorem placeMap_inj (m B S Q : ℕ) (h : S + m ≤ Q ∨ Q + B ≤ S) : Function.Injective (placeMap m B S Q) := by
  intro a b hab
  unfold placeMap at hab
  split_ifs at hab <;> omega

theorem compact_place (hC : CompactStmt) (w s n S Q : ℕ) (hs : 0 < s) (mark : Word w → Bool)
    (hn : n < 2 ^ w) (hd : S + s * n ≤ Q ∨ Q + 2 ^ 1000 * s * n ≤ S) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧
      c.cost ≤ 2 * (2 ^ 1000 * s * n) ∧
      (∀ g ∈ c, ∀ i, (S ≤ g.addr i ∧ g.addr i < S + s * n) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + 2 ^ 1000 * s * n)) ∧
      ∃ σ : (Fin n → Bool) → Equiv.Perm (Fin n),
      (∀ x : Fin n → Rec w s, OptCompact.IsTightCompaction (fun r => mark (OptCompact.header hs r)) x
        (x ∘ σ (fun i => mark (OptCompact.header hs (x i))))) ∧
      ∀ (mem : ℕ → Word w) (t : c.Tape),
        (∀ a, Q ≤ a → a < Q + 2 ^ 1000 * s * n → mem a = Word.zero w) →
        c.run t mem = writeRecs mem S (readRecs w s n S mem ∘
          σ (fun i => mark (OptCompact.header hs (readRecs w s n S mem i)))) := by
  classical
  set B := 2 ^ 1000 * s * n with hB
  obtain ⟨c0, hdet, har, hcost, σ, hsort⟩ := hC w s n hs mark hn
  have hinj := placeMap_inj (s * n) B S Q hd
  let c1 := renC (cmpC c0 (s * n)) (placeMap (s * n) B S Q) hinj
  let c2 := fillC Q B (Word.zero w)
  have hlt : ∀ g ∈ cmpC c0 (s * n), ∀ i, g.addr i < s * n + B := by
    intro g hg i; have := cmpC_addr_lt c0 (s * n) g hg i; omega
  refine ⟨c1 ++ c2, ?_, ?_, ?_, ?_, σ, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact renC_det (renC_det hdet _ _) _ _ g hg
    · exact fillC_det _ _ _ g hg
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact renC_arity (renC_arity har _ _) _ _ g hg
    · exact (fillC_arity _ _ _ g hg).trans (by norm_num)
  · rw [cost_append, fillC_cost]
    have hc1 : c1.cost = c0.cost := by
      simp only [c1]; rw [renC_cost, cmpC_cost]
    rw [hc1]; omega
  · intro g hg i
    rcases List.mem_append.mp hg with hg | hg
    · simp only [c1, renC, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have := hlt g' hg' i
      have e : (renGate g' _ hinj).addr i = placeMap (s * n) B S Q (g'.addr i) := rfl
      rw [e]; unfold placeMap; split_ifs <;> omega
    · have := fillC_addr _ _ _ g hg i; omega
  · intro x
    obtain ⟨h1, h2⟩ := hsort x (tapeNe c0).some
    rw [h1] at h2; exact h2
  · intro mem t hz
    set x := readRecs w s n S mem with hx
    set u := tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) (tapeAppend c1 c2 t).1)
    obtain ⟨h1, _⟩ := hsort x u
    rw [← h1, run_append, run_fillC]
    funext a
    unfold writeRecs
    by_cases hf : Q ≤ a ∧ a < Q + B
    · rw [if_pos hf, dif_neg (by omega), hz a hf.1 hf.2]
    rw [if_neg hf]
    by_cases hA : S ≤ a ∧ a < S + s * n
    · rw [dif_pos hA]
      obtain ⟨b, rfl⟩ : ∃ b, a = S + b := ⟨a - S, by omega⟩
      have hb : b < s * n := by omega
      have e1 := congrFun (run_renC_img (placeMap (s * n) B S Q) hinj (cmpC c0 (s * n))
        (tapeAppend c1 c2 t).1 mem) b
      have hpb : placeMap (s * n) B S Q b = S + b := by simp [placeMap, hb]
      simp only [hpb] at e1
      rw [e1, cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => by
        apply hz
        · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega
        · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega) b hb]
      have hview : (fun b => if b < s * n then mem (placeMap (s * n) B S Q b) else Word.zero w) =
          loadRecs x := by
        rw [← readRecs_view_load hs]
        funext b; split_ifs with h
        · simp [placeMap, h, Nat.add_comm]
        · rfl
      rw [hview]
      unfold readRecs
      congr 1
      have := Nat.div_add_mod b s
      simp only [Nat.add_sub_cancel_left]; omega
    · rw [dif_neg hA]
      apply run_untouched
      intro g hg i heq
      simp only [c1, renC, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      have := hlt g' hg' i
      revert heq
      show placeMap _ _ _ _ (g'.addr i) ≠ a
      unfold placeMap; split_ifs <;> omega

end PerfORAM

end


-- ===== Solutions.PerfORAM.ORPB =====
section

/-! # A linear-space perfect ORP: exact random bisection + tight compaction

`orpB`: for records at `[S, S + s n)`, a counter cell `Z < S` and a compaction scratch window
`[Q, Q + 2^1000 s n)` (`S + s n ≤ Q`), both zero before (and after), a randomized circuit whose
final memory is distributed as `writeRecs mem S (clr x ∘ π)`, `π` uniform (`clr` zeroes word 0).
Footprint: `{Z} ∪ [S, S + s n) ∪ [Q, Q + 2^1000 s n)` — linear. Uses only `tight_compaction`. -/

namespace PerfORAM.MP

open OblivCircuit Finset Circ OptShuffleAux

variable {w : ℕ}

def clr {s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) : Fin n → Rec w s :=
  fun i => Function.update (x i) ⟨0, hs⟩ (Word.zero w)

def setH {s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) (A : Fin n → Bool) : Fin n → Rec w s :=
  fun i => Function.update (x i) ⟨0, hs⟩ (bw w (A i))

def markOf (w : ℕ) : Word w → Bool := fun v => decide (v = bw w true)

theorem markOf_bw (hw : 1 ≤ w) (b : Bool) : markOf w (bw w b) = b := by
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  cases b
  · simp only [markOf, decide_eq_false_iff_not]
    intro h
    have := congrArg Fin.val h
    simp [bw, wn, Nat.mod_eq_of_lt h1] at this
  · simp [markOf]

theorem cntT_perm {n : ℕ} (A : Fin n → Bool) (σ : Equiv.Perm (Fin n)) : cntT (A ∘ σ) = cntT A := by
  unfold cntT
  apply Finset.card_bij (fun j _ => σ j)
  · intro j hj; simpa using hj
  · intro a _ b _ h; exact σ.injective h
  · intro j hj; refine ⟨σ.symm j, by simpa using hj, by simp⟩

theorem markL_props (s S Z n1 : ℕ) (hZ : Z < S) : ∀ (k i : ℕ), ∀ g ∈ markL (w := w) s S Z n1 hZ i k,
    g.k = 2 ∧ g.m ≤ k ∧ ∀ a, g.addr a = Z ∨ ∃ j, i ≤ j ∧ j < i + k ∧ g.addr a = S + s * j
  | 0, i, g, hg => by simp [markL] at hg
  | k + 1, i, g, hg => by
    simp only [markL, List.mem_cons] at hg
    rcases hg with rfl | hg
    · refine ⟨rfl, le_refl _, fun a => ?_⟩
      fin_cases a
      · left; rfl
      · right; exact ⟨i, le_refl _, by omega, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := markL_props s S Z n1 hZ k (i + 1) g hg
      refine ⟨h1, by omega, fun a => ?_⟩
      rcases h3 a with h | ⟨j, hj1, hj2, hj3⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, by omega, hj3⟩

theorem markL_cost (s S Z n1 : ℕ) (hZ : Z < S) : ∀ (k i : ℕ), (markL (w := w) s S Z n1 hZ i k).cost = 2 * k
  | 0, i => rfl
  | k + 1, i => by
    show 2 + (markL (w := w) s S Z n1 hZ (i + 1) k).cost = _
    rw [markL_cost s S Z n1 hZ k (i + 1)]; ring

/-- The state after the mark pass and the counter reset. -/
theorem postM_reset {s n : ℕ} (hs : 0 < s) (mem : ℕ → Word w) (S Z : ℕ) (hZ : Z < S)
    (hz : mem Z = Word.zero w) (B : Fin n → Bool) (v : Word w) :
    Function.update (postM mem S s 0 n Z B v) Z (Word.zero w) =
      writeRecs mem S (setH hs (readRecs w s n S mem) B) := by
  funext a
  by_cases haZ : a = Z
  · subst haZ; rw [Function.update_self, writeRecs_apply_out _ _ _ _ (by omega), hz]
  rw [Function.update_of_ne haZ]
  unfold postM; rw [if_neg haZ]
  by_cases h : S ≤ a ∧ a < S + s * n
  · obtain ⟨i, j, rfl⟩ := region_cases S a h
    rw [writeRecs_apply_in]
    obtain ⟨jv, hjv⟩ := j
    have e1 : (S + s * i + jv - S) / s = i := by
      rw [show S + s * i + jv - S = jv + s * i by omega, Nat.add_mul_div_left _ _ hs,
        Nat.div_eq_of_lt hjv]; simp
    have e2 : (S + s * i + jv - S) % s = jv := by
      rw [show S + s * i + jv - S = jv + s * i by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjv]
    unfold setH
    by_cases hj : jv = 0
    · subst hj
      simp only [Fin.val_mk, Nat.add_zero] at e1 e2 ⊢
      rw [dif_pos ⟨by omega, by rw [e2], by omega, by rw [e1]; have := i.2; omega⟩]
      simp only [Function.update_self]
      congr 2; ext; simp [Nat.mul_div_cancel_left _ hs]
    · rw [dif_neg (by rw [e2]; omega), Function.update_of_ne (by intro h'; exact hj (congrArg Fin.val h'))]
      rfl
  · rw [dif_neg (by
      rintro ⟨h1, h2, h3, h4⟩
      have := Nat.div_add_mod (a - S) s
      have : s * ((a - S) / s) < s * n := Nat.mul_lt_mul_of_pos_left (by omega) hs
      omega), writeRecs_apply_out _ _ _ _ (by omega)]


theorem tight_sigma (hw : 1 ≤ w) {s n : ℕ} (hs : 0 < s) (n₁ : ℕ) (σ : (Fin n → Bool) → Equiv.Perm (Fin n))
    (hT : ∀ x : Fin n → Rec w s, OptCompact.IsTightCompaction (fun r => markOf w (OptCompact.header hs r)) x
        (x ∘ σ (fun i => markOf w (OptCompact.header hs (x i))))) :
    ∀ A : Fin n → Bool, cntT A = n₁ → ∀ i, A (σ A i) = decide (i.val < n₁) := by
  intro A hA i
  let x : Fin n → Rec w s := fun i _ => bw w (A i)
  have hm : (fun i => markOf w (OptCompact.header hs (x i))) = A := funext fun i => markOf_bw hw (A i)
  have h := (hT x).2
  rw [hm] at h
  have hP : ∀ i j : Fin n, i ≤ j → A (σ A j) = true → A (σ A i) = true := by
    intro i j hij hj
    have := h i j hij
    simp only [Function.comp, x, OptCompact.header, markOf_bw hw] at this
    exact this hj
  exact prefix_marks (fun i => A (σ A i)) hP
    (by rw [show (fun i => A (σ A i)) = A ∘ σ A from rfl, cntT_perm, hA]) i

theorem perm_triv {n : ℕ} (hn : n ≤ 1) (π : Equiv.Perm (Fin n)) : π = 1 := by
  ext i; have := (π i).2; have := i.2; simp only [Equiv.Perm.coe_one, id_eq]; omega

noncomputable def baseC (S n : ℕ) : Circuit (Word w) := if n = 0 then [] else [Circ.setGate S (Word.zero w)]

theorem baseC_run {s n : ℕ} (hs : 0 < s) (hn : n ≤ 1) (S : ℕ) (t : (baseC (w := w) S n).Tape)
    (mem : ℕ → Word w) :
    Circuit.run (baseC S n) t mem = writeRecs mem S (clr hs (readRecs w s n S mem)) := by
  by_cases h0 : n = 0
  · subst h0
    have : Circuit.run (baseC (w := w) S 0) t mem = mem := by
      unfold baseC at t ⊢; rfl
    rw [this]; funext a; rw [writeRecs_apply_out]; omega
  · have h1 : n = 1 := by omega
    subst h1
    have : Circuit.run (baseC (w := w) S 1) t mem = Function.update mem S (Word.zero w) := by
      unfold baseC at t ⊢
      exact Circ.setGate_apply S (Word.zero w) mem _
    rw [this]; funext a
    by_cases h : S ≤ a ∧ a < S + s * 1
    · obtain ⟨i, ⟨j, hj⟩, rfl⟩ := region_cases S a h
      rw [writeRecs_apply_in]
      have hi : (i : ℕ) = 0 := by omega
      unfold clr
      by_cases hj0 : j = 0
      · subst hj0; simp [hi]
      · rw [Function.update_of_ne (by simp [hi]; omega), Function.update_of_ne (by
          intro h'; exact hj0 (congrArg Fin.val h'))]
        rfl
    · rw [writeRecs_apply_out _ _ _ _ (by omega), Function.update_of_ne (by omega)]

theorem unifFinset_congr {α : Type*} {s t : Finset α} (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    PMF.uniformOfFinset s hs = PMF.uniformOfFinset t ht := by subst h; rfl

theorem clr_setH {s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) (A : Fin n → Bool) :
    clr hs (setH hs x A) = clr hs x := by
  funext i; simp [clr, setH]

/-- **The linear-space perfect ORP.** -/
theorem orpB (hC : CompactStmt) (w s Z Q : ℕ) (hs : 0 < s) : ∀ n, n < 2 ^ w → ∀ S, ∀ hZ : Z < S,
    S + s * n ≤ Q →
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * s * n * (Nat.clog 2 n + 1) ∧
      (∀ g ∈ c, ∀ i, g.addr i = Z ∨ (S ≤ g.addr i ∧ g.addr i < S + s * n) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + 2 ^ 1000 * s * n)) ∧
      ∀ mem : ℕ → Word w, mem Z = Word.zero w →
        (∀ a, Q ≤ a → a < Q + 2 ^ 1000 * s * n → mem a = Word.zero w) →
        RunD c mem = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
          (fun π : Equiv.Perm (Fin n) => writeRecs mem S (clr hs (readRecs w s n S mem) ∘ ⇑π)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn S hZ hSQ
  by_cases hn1 : n ≤ 1
  · refine ⟨baseC S n, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg; unfold baseC at hg; split_ifs at hg <;> simp at hg; subst hg; show 1 ≤ 8; norm_num
    · intro g hg; unfold baseC at hg; split_ifs at hg <;> simp at hg; subst hg
      exact Nat.one_le_two_pow
    · unfold baseC; split_ifs with h
      · simp [Circuit.cost]
      · have : n = 1 := by omega
        subst this
        have : 1 ≤ 2 ^ 1002 * s * 1 * (Nat.clog 2 1 + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        simpa [Circuit.cost, Circ.setGate] using this
    · intro g hg i; unfold baseC at hg; split_ifs at hg with h <;> simp at hg; subst hg
      right; left; show S ≤ S ∧ S < S + s * n; constructor <;> [omega; (have : 0 < s * n := Nat.mul_pos hs (by omega); omega)]
    · intro mem _ _
      have hF : (fun π : Equiv.Perm (Fin n) => writeRecs mem S (clr hs (readRecs w s n S mem) ∘ ⇑π)) =
          fun _ => writeRecs mem S (clr hs (readRecs w s n S mem)) := by
        funext π; rw [perm_triv hn1 π]; rfl
      rw [hF]
      exact (RunD_det _ _ _ (fun t => baseC_run hs hn1 S t mem)).trans (PMF.map_const ..).symm
  -- n ≥ 2
  push_neg at hn1
  have hw : 1 ≤ w := by
    by_contra h; push_neg at h; interval_cases w; omega
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = (n + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ = n / 2 := ⟨_, rfl⟩
  have hL : Nat.clog 2 n = Nat.clog 2 n₁ + 1 := by
    rw [Nat.clog_of_two_le (by norm_num) (by omega), hn₁, show n + 2 - 1 = n + 1 by omega]
  have hL2 : Nat.clog 2 n₂ ≤ Nat.clog 2 n₁ := Nat.clog_mono_right 2 (by omega)
  have hsn : s * n = s * n₁ + s * n₂ := by rw [← Nat.mul_add]; congr 1; omega
  obtain ⟨c₁, a₁, m₁, k₁, ad₁, h₁⟩ := ih n₁ (by omega) (by omega) S hZ (by
    have := Nat.mul_le_mul_left s (show n₁ ≤ n by omega); omega)
  obtain ⟨c₂, a₂, m₂, k₂, ad₂, h₂⟩ := ih n₂ (by omega) (by omega) (S + s * n₁) (by omega) (by omega)
  obtain ⟨cc, dcc, acc, kcc, adcc, σ, hT, hcc⟩ :=
    compact_place hC w s n S Q hs (markOf w) hn (Or.inl hSQ)
  have hσ := tight_sigma hw hs n₁ σ hT
  have hn12 : n = n₁ + n₂ := by omega
  subst hn12
  refine ⟨(markL s S Z n₁ hZ 0 (n₁ + n₂) ++ [Circ.setGate Z (Word.zero w)]) ++ (cc ++ (c₁ ++ c₂)),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | hg | hg | hg
    · rw [(markL_props s S Z n₁ hZ _ _ g hg).1]; norm_num
    · show 1 ≤ 8; norm_num
    · exact acc g hg
    · exact a₁ g hg
    · exact a₂ g hg
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | hg | hg | hg
    · exact (markL_props s S Z n₁ hZ _ _ g hg).2.1.trans hn.le
    · exact Nat.one_le_two_pow
    · rw [dcc g hg]; exact Nat.one_le_two_pow
    · exact m₁ g hg
    · exact m₂ g hg
  · simp only [Circ.cost_append, markL_cost]
    have hset : Circuit.cost [Circ.setGate (W := Word w) Z (Word.zero w)] = 1 := by simp [Circuit.cost, Circ.setGate]
    rw [hset, hL]
    have k₂' : c₂.cost ≤ 2 ^ 1002 * s * n₂ * (Nat.clog 2 n₁ + 1) :=
      k₂.trans (Nat.mul_le_mul_left _ (by omega))
    generalize Nat.clog 2 n₁ = L at *
    have e : (2 : ℕ) ^ 1002 = 4 * 2 ^ 1000 := by
      rw [show (1002 : ℕ) = 1000 + 2 from rfl, pow_add]; ring
    rw [e] at k₁ k₂' ⊢
    have hK2 : 2 ≤ (2 : ℕ) ^ 1000 := Nat.le_self_pow (by norm_num) 2
    generalize (2 : ℕ) ^ 1000 = K at *
    have hKs : 2 ≤ K * s := le_trans hK2 (Nat.le_mul_of_pos_right K hs)
    have h1 : 2 * (n₁ + n₂) ≤ K * s * (n₁ + n₂) := Nat.mul_le_mul_right _ hKs
    have e2 : 4 * K * s * (n₁ + n₂) * (L + 1 + 1) =
        4 * K * s * n₁ * (L + 1) + 4 * K * s * n₂ * (L + 1) + 4 * (K * s * (n₁ + n₂)) := by ring
    rw [e2]
    clear e2 e
    omega
  · intro g hg i
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | rfl) | hg | hg | hg
    · rcases (markL_props s S Z n₁ hZ _ _ g hg).2.2 i with h | ⟨j, _, hj2, hj3⟩
      · left; exact h
      · right; left; rw [hj3]
        have : s * j < s * (n₁ + n₂) := Nat.mul_lt_mul_of_pos_left (by omega) hs
        omega
    · left; rfl
    · rcases adcc g hg i with h | h
      · right; left; exact h
      · right; right; exact h
    · rcases ad₁ g hg i with h | h | h
      · left; exact h
      · right; left; omega
      · right; right
        have := Nat.mul_le_mul_left (2 ^ 1000 * s) (show n₁ ≤ n₁ + n₂ by omega)
        omega
    · rcases ad₂ g hg i with h | h | h
      · left; exact h
      · right; left; omega
      · right; right
        have := Nat.mul_le_mul_left (2 ^ 1000 * s) (show n₂ ≤ n₁ + n₂ by omega)
        omega
  · intro mem hz hQ
    classical
    set x := readRecs w s (n₁ + n₂) S mem with hx
    have hne := nonempty_balanced (n₁ + n₂) n₁ (by omega)
    have hne0 : (univ.filter fun B : Fin (n₁ + n₂) → Bool => cntT B = n₁ - 0).Nonempty := by
      simpa using hne
    -- the mark phase
    have hmark : RunD (markL s S Z n₁ hZ 0 (n₁ + n₂) ++ [Circ.setGate Z (Word.zero w)]) mem =
        (PMF.uniformOfFinset _ hne).map (fun B => writeRecs mem S (setH hs x B)) := by
      rw [RunD_append]
      have e1 : RunD (markL s S Z n₁ hZ 0 (n₁ + n₂)) mem =
          (PMF.uniformOfFintype (markL (w := w) s S Z n₁ hZ 0 (n₁ + n₂)).Tape).map (fun t =>
            postM mem S s 0 (n₁ + n₂) Z (bitsV s S Z n₁ hZ 0 (n₁ + n₂) 0 t)
              (wn w (0 + cntT (bitsV s S Z n₁ hZ 0 (n₁ + n₂) 0 t)))) := by
        unfold RunD; congr 1; funext t
        have := run_markL s S Z n₁ hs hZ (n₁ + n₂) 0 t mem (by rw [hz]; show 0 + (n₁ + n₂) < 2 ^ w; omega)
        rw [this, hz]; rfl
      have e2 : ∀ m : ℕ → Word w, RunD [Circ.setGate Z (Word.zero w)] m =
          PMF.pure (Function.update m Z (Word.zero w)) :=
        fun m => RunD_det _ _ _ (fun t => Circ.setGate_apply Z (Word.zero w) m t.1)
      rw [e1, PMF.bind_map]
      simp only [Function.comp_def, e2]
      rw [show ∀ (p : PMF (markL (w := w) s S Z n₁ hZ 0 (n₁ + n₂)).Tape) (g : _ → ℕ → Word w),
          p.bind (fun a => PMF.pure (g a)) = p.map g from fun p g => PMF.bind_pure_comp g p]
      simp only [postM_reset hs mem S Z hZ hz]
      have hb := bits_uniform (w := w) s S Z n₁ hZ (n₁ + n₂) 0 0 (by omega) hne0
      have hcomp : (fun t => writeRecs mem S (setH hs (readRecs w s (n₁ + n₂) S mem)
          (bitsV (w := w) s S Z n₁ hZ 0 (n₁ + n₂) 0 t))) = (fun B => writeRecs mem S (setH hs x B)) ∘
          bitsV (w := w) s S Z n₁ hZ 0 (n₁ + n₂) 0 := rfl
      rw [hcomp, ← PMF.map_comp, hb, unifFinset_congr (by simp) hne0 hne]
    -- the rest, for a fixed mark vector
    have hrest : ∀ B : Fin (n₁ + n₂) → Bool, RunD (cc ++ (c₁ ++ c₂)) (writeRecs mem S (setH hs x B)) =
        (PMF.uniformOfFintype (Equiv.Perm (Fin n₁))).bind (fun π₁ =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n₂))).map (fun π₂ =>
            writeRecs mem S (clr hs x ∘ ⇑((σ B * OptShuffle.blockPerm π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂))))))) := by
      intro B
      set M1 := writeRecs mem S (setH hs x B) with hM1
      have hM1x : readRecs w s (n₁ + n₂) S M1 = setH hs x B := readRecs_writeRecs _ _ _
      have hmk : (fun i => markOf w (OptCompact.header hs (setH hs x B i))) = B := by
        funext i; simp [OptCompact.header, setH, markOf_bw hw]
      set y := setH hs x B ∘ σ B with hy
      set M2 := writeRecs mem S y with hM2
      have hcc' : RunD cc M1 = PMF.pure M2 := RunD_det _ _ _ (fun t => by
        rw [hcc M1 t (fun a h1 h2 => by
          rw [hM1, writeRecs_apply_out _ _ _ _ (by omega)]; exact hQ a h1 h2), hM1x, hmk, hM1,
          writeRecs_writeRecs])
      rw [RunD_append, hcc', PMF.pure_bind, RunD_append]
      have hM2Z : M2 Z = Word.zero w := by rw [hM2, writeRecs_apply_out _ _ _ _ (by omega)]; exact hz
      have hQ1 : ∀ a, Q ≤ a → a < Q + 2 ^ 1000 * s * n₁ → mem a = Word.zero w := fun a h1 h2 =>
        hQ a h1 (by have := Nat.mul_le_mul_left (2 ^ 1000 * s) (show n₁ ≤ n₁ + n₂ by omega); omega)
      have hQ2 : ∀ a, Q ≤ a → a < Q + 2 ^ 1000 * s * n₂ → mem a = Word.zero w := fun a h1 h2 =>
        hQ a h1 (by have := Nat.mul_le_mul_left (2 ^ 1000 * s) (show n₂ ≤ n₁ + n₂ by omega); omega)
      have hM2Q : ∀ a, Q ≤ a → a < Q + 2 ^ 1000 * s * n₁ → M2 a = Word.zero w := fun a h1 h2 => by
        rw [hM2, writeRecs_apply_out _ _ _ _ (by omega)]; exact hQ1 a h1 h2
      rw [h₁ M2 hM2Z hM2Q, PMF.bind_map]
      congr 1; funext π₁
      show RunD c₂ (writeRecs M2 S (clr hs (readRecs w s n₁ S M2) ∘ ⇑π₁)) = _
      have hl : readRecs w s n₁ S M2 = fun i => y (Fin.castAdd n₂ i) := by
        rw [readRecs_left (n₂ := n₂), hM2, readRecs_writeRecs]
      set A₁ : Fin n₁ → Rec w s := clr hs (fun i => y (Fin.castAdd n₂ i)) ∘ ⇑π₁ with hA₁
      set Y : Fin (n₁ + n₂) → Rec w s := Fin.append A₁ (fun i => y (Fin.natAdd n₁ i)) with hY
      have hM3 : writeRecs M2 S (clr hs (readRecs w s n₁ S M2) ∘ ⇑π₁) = writeRecs mem S Y := by
        rw [hl, hM2]; exact writeRecs_left _ _ _ _
      rw [hM3]
      have hM3Z : writeRecs mem S Y Z = Word.zero w := by rw [writeRecs_apply_out _ _ _ _ (by omega)]; exact hz
      have hM3Q : ∀ a, Q ≤ a → a < Q + 2 ^ 1000 * s * n₂ → writeRecs mem S Y a = Word.zero w :=
        fun a h1 h2 => by rw [writeRecs_apply_out _ _ _ _ (by omega)]; exact hQ2 a h1 h2
      rw [h₂ _ hM3Z hM3Q]
      congr 1; funext π₂
      rw [readRecs_right (n₁ := n₁), readRecs_writeRecs, writeRecs_right]
      congr 1
      have eL : (fun i => Y (Fin.castAdd n₂ i)) = A₁ := by funext i; simp [hY]
      have eR : (fun i => Y (Fin.natAdd n₁ i)) = fun i => y (Fin.natAdd n₁ i) := by funext i; simp [hY]
      rw [eL, eR, hA₁]
      have eC : ∀ (z : Fin n₂ → Rec w s), clr hs z = clr hs z := fun _ => rfl
      rw [show clr hs (fun i => y (Fin.natAdd n₁ i)) ∘ ⇑π₂ = (fun i => clr hs y (Fin.natAdd n₁ i)) ∘ ⇑π₂ from rfl,
        show clr hs (fun i => y (Fin.castAdd n₂ i)) ∘ ⇑π₁ = (fun i => clr hs y (Fin.castAdd n₂ i)) ∘ ⇑π₁ from rfl,
        append_comp_blockPerm, Fin.append_castAdd_natAdd, Equiv.Perm.coe_mul, hy]
      rw [show clr hs (setH hs x B ∘ ⇑(σ B)) = clr hs (setH hs x B) ∘ ⇑(σ B) from rfl, clr_setH]
      rfl
    rw [RunD_append, hmark, PMF.bind_map]
    have hfun : RunD (cc ++ (c₁ ++ c₂)) ∘ (fun B => writeRecs mem S (setH hs x B)) = fun B =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin n₁))).bind (fun π₁ =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin n₂))).map (fun π₂ =>
            writeRecs mem S (clr hs x ∘ ⇑((σ B * OptShuffle.blockPerm π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂))))))) := funext hrest
    rw [hfun, ← bisect_uniform n₁ n₂ σ hσ hne, PMF.map_bind]
    congr 1; funext B
    rw [PMF.map_bind]
    congr 1; funext π₁
    rw [PMF.map_comp]; rfl

end PerfORAM.MP

end


-- ===== Solutions.PerfORAM.Rebuild =====
section

set_option autoImplicit false

/-! # PerfORAM.Rebuild — U2: the rebuild circuit of level `j` as a `RunD` chain

Records have `sR = 72` words: `0` key, `1` tag (0 empty, 1 live, 2 dummy, 3 consumed, 4 message),
`2` id (block id / dummy number / message target), `3,4` pointer to child `2b` (level, slot),
`5,6` pointer to child `2b+1`, `7` slot (level records) / child bit (messages), `8` child slot
(messages), `8..71` data.

Regions (`RL`): `A = [Ub, Ub + 72·nA)` (unit + levels `1..j`; its last `nL` records are level `j` at
`Lb = Ub + 72·(nA - nL)`), work regions `W` (`2nL+1` records) and `W3` (`2nL+1` records), root
record `Rt`, DP table of level `j` at `DPj` (`nL` cells), DP tables of levels `< j` at `[DPlo, DPhi)`.

Phases: `preC` (live flag, sort live-last, relabel into level `j`, zero sources) — `corp` (the
perfect ORP of level `j`, a parameter) — `postC` (routing keys + messages + root, sort, DP table,
window-3 pointer update with restore keys, sort back, copy back, zero work regions). -/

namespace PerfORAM.Rebuild

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt Circ

variable {w : ℕ}

abbrev sR : ℕ := 72
abbrev R72 (w : ℕ) := Rec w sR

def z (w : ℕ) : Word w := Word.zero w

/-- Layout of one rebuild. -/
structure RL where
  j : ℕ
  nA : ℕ
  nL : ℕ
  Ub : ℕ
  Wb : ℕ
  W3b : ℕ
  Rt : ℕ
  DPj : ℕ
  DPlo : ℕ
  DPhi : ℕ
  BIG : ℕ

def RL.Lb (L : RL) : ℕ := L.Ub + sR * (L.nA - L.nL)
def RL.nW (L : RL) : ℕ := 2 * L.nL + 1

def tagv (r : R72 w) : ℕ := (r 1).val
def idv (r : R72 w) : ℕ := (r 2).val

/-- R1: live flag in the key word. -/
def fLive : ℕ → (Fin 1 → R72 w) → R72 w := fun _ x =>
  Function.update (x 0) 0 (wN w (if tagv (x 0) = 1 then 1 else 0))

def dummyRec (w : ℕ) (c : ℕ) : R72 w := fun k =>
  if k.val = 1 then wN w 2 else if k.val = 2 then wN w c else z w

/-- R3: keep live records (key cleared), others become dummy `i`. -/
def fRelab : ℕ → (Fin 1 → R72 w) → R72 w := fun i x =>
  if (x 0 0).val = 1 then Function.update (x 0) 0 (z w) else dummyRec w i

/-- Routing key of a level record. -/
def rkey (L : RL) (r : R72 w) : ℕ :=
  if tagv r = 2 then idv r else if tagv r = 1 then L.nL + 4 * idv r else L.BIG

/-- R6a: level record `i` with slot `i` and routing key. -/
def fRec (L : RL) : ℕ → (Fin 1 → R72 w) → R72 w := fun i x =>
  Function.update (Function.update (x 0) 7 (wN w i)) 0 (wN w (rkey L (x 0)))

def msgRec (L : RL) (i : ℕ) (r : R72 w) : R72 w := fun k =>
  if tagv r = 1 then
    (if k.val = 0 then wN w (L.nL + 4 * (idv r / 2) + 1 + idv r % 2) else if k.val = 1 then wN w 4
      else if k.val = 2 then wN w (idv r / 2) else if k.val = 7 then wN w (idv r % 2)
      else if k.val = 8 then wN w i else z w)
  else (if k.val = 0 then wN w L.BIG else z w)

/-- R6b: the message of level record `i` to its parent. -/
def fMsg (L : RL) : ℕ → (Fin 1 → R72 w) → R72 w := fun i x => msgRec L i (x 0)

/-- R6c: the root record with its routing key. -/
def fRoot (L : RL) : ℕ → (Fin 1 → R72 w) → R72 w := fun _ x => Function.update (x 0) 0 (wN w (L.nL + 4))

/-- R8: DP entry `c` = slot of the `c`-th record if it is a dummy. -/
def fDP : ℕ → (Fin 1 → R72 w) → Rec w 1 := fun _ x _ => if tagv (x 0) = 2 then x 0 7 else z w

/-- Does message `m` (at sorted position `i' < nW`) target record `r` with child bit `β`? -/
def hits (L : RL) (i' : ℕ) (m r : R72 w) (β : ℕ) : Bool :=
  decide (i' < L.nW ∧ tagv m = 4 ∧ idv m = idv r ∧ (m 7).val = β)

def newPtr (L : RL) (i : ℕ) (x : Fin 3 → R72 w) (β : ℕ) (old : Word w × Word w) :
    Word w × Word w :=
  if tagv (x 0) = 1 ∧ hits L (i + 1) (x 1) (x 0) β = true then (wN w L.j, x 1 8)
  else if tagv (x 0) = 1 ∧ hits L (i + 2) (x 2) (x 0) β = true then (wN w L.j, x 2 8)
  else old

/-- Restore key: slot for level records, `nL` for the root, `nL+1` for messages. -/
def bkey (L : RL) (r : R72 w) : ℕ :=
  if tagv r = 1 ∧ idv r = 1 then L.nL else if tagv r = 1 ∨ tagv r = 2 then (r 7).val else L.nL + 1

/-- R9: window-3 pointer update. -/
def fWin (L : RL) : ℕ → (Fin 3 → R72 w) → R72 w := fun i x k =>
  if k.val = 0 then wN w (bkey L (x 0))
  else if k.val = 3 then (newPtr L i x 0 (x 0 3, x 0 4)).1
  else if k.val = 4 then (newPtr L i x 0 (x 0 3, x 0 4)).2
  else if k.val = 5 then (newPtr L i x 1 (x 0 5, x 0 6)).1
  else if k.val = 6 then (newPtr L i x 1 (x 0 5, x 0 6)).2
  else x 0 k

/-- R11: copy with the key cleared. -/
def fClr : ℕ → (Fin 1 → R72 w) → R72 w := fun _ x => Function.update (x 0) 0 (z w)

def keyV' : Word w → ℕ := fun v => v.val

noncomputable def preC (L : RL) : Circuit (Word w) :=
  xformC sR sR 1 L.nA L.Ub L.Wb fLive (by norm_num) ++
  sortS sR L.nA L.Wb keyV' ++
  xformC sR sR 1 L.nL (L.Wb + sR * (L.nA - L.nL)) L.Lb fRelab (by norm_num) ++
  fillC L.Ub (sR * (L.nA - L.nL)) (z w) ++
  fillC L.DPlo (L.DPhi - L.DPlo) (z w) ++
  fillC L.Wb (sR * L.nA) (z w)

noncomputable def postC (L : RL) : Circuit (Word w) :=
  xformC sR sR 1 L.nL L.Lb L.Wb (fRec L) (by norm_num) ++
  xformC sR sR 1 L.nL L.Lb (L.Wb + sR * L.nL) (fMsg L) (by norm_num) ++
  xformC sR sR 1 1 L.Rt (L.Wb + sR * (2 * L.nL)) (fRoot L) (by norm_num) ++
  sortS sR L.nW L.Wb keyV' ++
  xformC sR 1 1 L.nL L.Wb L.DPj fDP (by norm_num) ++
  xformC sR sR 3 L.nW L.Wb L.W3b (fWin L) (by norm_num) ++
  sortS sR L.nW L.W3b keyV' ++
  xformC sR sR 1 L.nL L.W3b L.Lb fClr (by norm_num) ++
  xformC sR sR 1 1 (L.W3b + sR * L.nL) L.Rt fClr (by norm_num) ++
  fillC L.Wb (sR * (L.nW + 2)) (z w) ++
  fillC L.W3b (sR * L.nW) (z w)

/-- The rebuild of level `j`, with the ORP circuit `corp` of level `j` as a parameter. -/
noncomputable def rb (L : RL) (corp : Circuit (Word w)) : Circuit (Word w) := preC L ++ corp ++ postC L

attribute [local irreducible] xformC sortS fillC in
theorem det_preC (L : RL) : (preC (w := w) L).Deterministic := by
  unfold preC
  repeat' apply det_append
  all_goals first | exact (det_xformC _ _ _ _ _ _ _ _) | exact (det_sortS _ _ _ _) | exact (fillC_det _ _ _)

attribute [local irreducible] xformC sortS fillC in
theorem det_postC (L : RL) : (postC (w := w) L).Deterministic := by
  unfold postC
  repeat' apply det_append
  all_goals first | exact (det_xformC _ _ _ _ _ _ _ _) | exact (det_sortS _ _ _ _) | exact (fillC_det _ _ _)

/-- **Law of the rebuild circuit.** If the ORP circuit permutes level `j` uniformly (with word 0 cleared)
from the memory after `preC`, the rebuild's final memory is the deterministic post-processing of the
uniformly permuted level. -/
theorem RunD_rb (L : RL) (corp : Circuit (Word w)) (mem : ℕ → Word w)
    (hcorp : RunD corp (runD (preC L) mem) = (PMF.uniformOfFintype (Equiv.Perm (Fin L.nL))).map
      (fun π : Equiv.Perm (Fin L.nL) => writeRecs (runD (preC L) mem) L.Lb (MP.clr (by norm_num : 0 < sR)
        (readRecs w sR L.nL L.Lb (runD (preC L) mem)) ∘ ⇑π))) :
    RunD (rb L corp) mem = (PMF.uniformOfFintype (Equiv.Perm (Fin L.nL))).map
      (fun π : Equiv.Perm (Fin L.nL) => runD (postC L) (writeRecs (runD (preC L) mem) L.Lb (MP.clr (by norm_num : 0 < sR)
        (readRecs w sR L.nL L.Lb (runD (preC L) mem)) ∘ ⇑π))) := by
  unfold rb
  rw [RunD_append, RunD_append, RunD_det _ _ _ (fun t => run_eq_runD _ (det_preC L) t mem), PMF.pure_bind,
    hcorp, PMF.bind_map]
  have : ∀ m, RunD (postC (w := w) L) m = PMF.pure (runD (postC L) m) :=
    fun m => RunD_det _ _ _ (fun t => run_eq_runD _ (det_postC L) t m)
  simp only [Function.comp_def, this]
  rfl

/-! ### Deterministic phases in closed form -/

/-- Sorted record array (by `keyV'` of word 0). -/
noncomputable def srt (n d : ℕ) (mem : ℕ → Word w) : Fin n → R72 w :=
  readRecs w sR n d mem ∘ permOf (network n).comparators
    (fun i => keyV' (header (by norm_num : 0 < sR) (readRecs w sR n d mem i)))

theorem runD_sortS' (n d : ℕ) (mem : ℕ → Word w) :
    runD (sortS sR n d keyV') mem = writeRecs mem d (srt n d mem) := by
  obtain ⟨t⟩ : Nonempty (sortS (w := w) sR n d keyV').Tape := inferInstance
  rw [← run_eq_runD _ (det_sortS _ _ _ _) t mem]
  exact (sortS_spec sR n d (by norm_num) keyV' mem t).1

theorem runD_fillC' (lo len : ℕ) (v : Word w) (mem : ℕ → Word w) :
    runD (fillC lo len v) mem = fun a => if lo ≤ a ∧ a < lo + len then v else mem a := by
  obtain ⟨t⟩ : Nonempty (fillC lo len v).Tape := inferInstance
  rw [← run_eq_runD _ (fillC_det _ _ _) t mem]
  exact run_fillC lo v len t mem

def fillF (lo len : ℕ) (mem : ℕ → Word w) : ℕ → Word w := fun a => if lo ≤ a ∧ a < lo + len then z w else mem a

noncomputable def pre1 (L : RL) (mem : ℕ → Word w) : ℕ → Word w :=
  writeRecs mem L.Wb (fun i : Fin L.nA => fLive i (win sR 1 L.Ub mem i))
noncomputable def pre2 (L : RL) (mem : ℕ → Word w) : ℕ → Word w :=
  writeRecs (pre1 L mem) L.Wb (srt L.nA L.Wb (pre1 L mem))
noncomputable def pre3 (L : RL) (mem : ℕ → Word w) : ℕ → Word w :=
  writeRecs (pre2 L mem) L.Lb (fun i : Fin L.nL => fRelab i (win sR 1 (L.Wb + sR * (L.nA - L.nL)) (pre2 L mem) i))
noncomputable def preF (L : RL) (mem : ℕ → Word w) : ℕ → Word w :=
  fillF L.Wb (sR * L.nA) (fillF L.DPlo (L.DPhi - L.DPlo) (fillF L.Ub (sR * (L.nA - L.nL)) (pre3 L mem)))

/-- Disjointness assumptions of the layout. -/
structure RL.Ok (L : RL) : Prop where
  hnL : L.nL ≤ L.nA
  hW : L.Ub + sR * (L.nA + 1) ≤ L.Wb
  hW3 : L.Wb + sR * (L.nW + 3) ≤ L.W3b
  hRt : L.Rt + sR * 2 ≤ L.Ub
  hDP : L.W3b + sR * L.nW ≤ L.DPlo ∧ L.DPlo ≤ L.DPhi ∧ L.DPhi ≤ L.DPj

theorem runD_preC (L : RL) (hL : L.Ok) (mem : ℕ → Word w) : runD (preC L) mem = preF L mem := by
  have h1 := hL.hW; have h5 := hL.hnL
  simp only [RL.Lb, sR] at *
  simp only [preC, runD_append]
  rw [runD_xformC _ _ _ _ _ _ _ _ (by (try simp only [RL.Lb, RL.nW, sR]); first | (left; omega) | (right; omega)), runD_sortS',
    runD_xformC _ _ _ _ _ _ _ _ (by (try simp only [RL.Lb, RL.nW, sR]); first | (left; omega) | (right; omega)),
    runD_fillC', runD_fillC', runD_fillC']
  rfl
noncomputable def post1a (L : RL) (m : ℕ → Word w) : ℕ → Word w :=
  writeRecs m L.Wb (fun i : Fin L.nL => fRec L i (win sR 1 L.Lb m i))
noncomputable def post1b (L : RL) (m : ℕ → Word w) : ℕ → Word w :=
  writeRecs (post1a L m) (L.Wb + sR * L.nL) (fun i : Fin L.nL => fMsg L i (win sR 1 L.Lb (post1a L m) i))
noncomputable def post1 (L : RL) (m : ℕ → Word w) : ℕ → Word w :=
  writeRecs (post1b L m) (L.Wb + sR * (2 * L.nL)) (fun i : Fin 1 => fRoot L i (win sR 1 L.Rt (post1b L m) i))
noncomputable def post2 (L : RL) (m : ℕ → Word w) : ℕ → Word w :=
  writeRecs (post1 L m) L.Wb (srt L.nW L.Wb (post1 L m))
noncomputable def post3 (L : RL) (m : ℕ → Word w) : ℕ → Word w :=
  writeRecs (post2 L m) L.DPj (fun i : Fin L.nL => fDP i (win sR 1 L.Wb (post2 L m) i))
noncomputable def post4 (L : RL) (m : ℕ → Word w) : ℕ → Word w :=
  writeRecs (post3 L m) L.W3b (fun i : Fin L.nW => fWin L i (win sR 3 L.Wb (post3 L m) i))
noncomputable def post5 (L : RL) (m : ℕ → Word w) : ℕ → Word w :=
  writeRecs (post4 L m) L.W3b (srt L.nW L.W3b (post4 L m))
noncomputable def post6 (L : RL) (m : ℕ → Word w) : ℕ → Word w :=
  writeRecs (post5 L m) L.Lb (fun i : Fin L.nL => fClr i (win sR 1 L.W3b (post5 L m) i))
noncomputable def post7 (L : RL) (m : ℕ → Word w) : ℕ → Word w :=
  writeRecs (post6 L m) L.Rt (fun i : Fin 1 => fClr i (win sR 1 (L.W3b + sR * L.nL) (post6 L m) i))
noncomputable def postF (L : RL) (m : ℕ → Word w) : ℕ → Word w :=
  fillF L.W3b (sR * L.nW) (fillF L.Wb (sR * (L.nW + 2)) (post7 L m))

set_option maxHeartbeats 1000000 in
theorem runD_postC (L : RL) (hL : L.Ok) (m : ℕ → Word w) : runD (postC L) m = postF L m := by
  have h1 := hL.hW; have h2 := hL.hW3; have h3 := hL.hRt; have h4 := hL.hDP; have h5 := hL.hnL
  simp only [RL.nW, RL.Lb, sR] at h1 h2 h3 h4 h5
  simp only [postC, runD_append]
  rw [runD_xformC _ _ _ _ _ _ _ _ (by (try simp only [RL.Lb, RL.nW, sR]); first | (left; omega) | (right; omega)),
    runD_xformC _ _ _ _ _ _ _ _ (by (try simp only [RL.Lb, RL.nW, sR]); first | (left; omega) | (right; omega)),
    runD_xformC _ _ _ _ _ _ _ _ (by (try simp only [RL.Lb, RL.nW, sR]); first | (left; omega) | (right; omega)), runD_sortS',
    runD_xformC _ _ _ _ _ _ _ _ (by (try simp only [RL.Lb, RL.nW, sR]); first | (left; omega) | (right; omega)),
    runD_xformC _ _ _ _ _ _ _ _ (by (try simp only [RL.Lb, RL.nW, sR]); first | (left; omega) | (right; omega)),
    runD_sortS', runD_xformC _ _ _ _ _ _ _ _ (by (try simp only [RL.Lb, RL.nW, sR]); first | (left; omega) | (right; omega)),
    runD_xformC _ _ _ _ _ _ _ _ (by (try simp only [RL.Lb, RL.nW, sR]); first | (left; omega) | (right; omega)),
    runD_fillC', runD_fillC']
  rfl

end PerfORAM.Rebuild

end


-- ===== Solutions.PerfORAM.SortFacts =====
section

set_option autoImplicit false

/-! # PerfORAM.SortFacts — positions in sorted arrays (U2 semantics)

* `pos_eq_card`: in an array sorted by `k`, an entry whose key is unique sits at position
  `#{entries with smaller key}`.
* `card_lt_perm`: that count is invariant under permuting the array.
* `ones_iff`: in a sorted 0/1 array with `m` ones, position `i` holds a one iff `n - m ≤ i`. -/

namespace PerfORAM.SortFacts

open Finset

variable {α : Type} {n : ℕ}

theorem pos_eq_card (y : Fin n → α) (k : α → ℕ) (hmono : Monotone (k ∘ y)) (p : Fin n)
    (huniq : ∀ i, k (y i) = k (y p) → i = p) :
    (p : ℕ) = (univ.filter fun i => k (y i) < k (y p)).card := by
  have : (univ.filter fun i => k (y i) < k (y p)) = Iio p := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iio]
    constructor
    · intro h
      by_contra hc; push Not at hc
      have := hmono hc; simp only [Function.comp] at this; omega
    · intro h
      have h1 := hmono h.le; simp only [Function.comp] at h1
      rcases lt_or_eq_of_le h1 with h2 | h2
      · exact h2
      · exact absurd (huniq i h2) (ne_of_lt h)
  rw [this, Fin.card_Iio]

theorem card_lt_perm (x : Fin n → α) (k : α → ℕ) (τ : Equiv.Perm (Fin n)) (c : ℕ) :
    (univ.filter fun i => k (x (τ i)) < c).card = (univ.filter fun e => k (x e) < c).card := by
  refine card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro a _ b _ h; exact τ.injective h
  · intro e he; exact ⟨τ.symm e, by simpa using he, by simp⟩

/-- Sorted 0/1 keys: the ones form the final segment of length `m`. -/
theorem ones_iff (key : Fin n → ℕ) (hmono : Monotone key) (h01 : ∀ i, key i ≤ 1) (i : Fin n) :
    key i = 1 ↔ n - (univ.filter fun i => key i = 1).card ≤ i := by
  constructor
  · intro hi
    have hsub : (Ici i) ⊆ univ.filter fun i => key i = 1 := by
      intro i' hi'
      simp only [mem_Ici] at hi'
      have := hmono hi'; have := h01 i'
      simp only [mem_filter, mem_univ, true_and]; omega
    have := card_le_card hsub
    rw [Fin.card_Ici] at this; omega
  · intro hi
    by_contra hne
    have h0 : key i = 0 := by have := h01 i; omega
    have hsub : (univ.filter fun i => key i = 1) ⊆ Ioi i := by
      intro i' hi'
      simp only [mem_filter, mem_univ, true_and] at hi'
      simp only [mem_Ioi]
      by_contra hc; push Not at hc
      have := hmono hc; omega
    have := card_le_card hsub
    rw [Fin.card_Ioi] at this; omega

end PerfORAM.SortFacts

end


-- ===== Solutions.PerfORAM.RbSem =====
section

set_option autoImplicit false

/-! # PerfORAM.RbSem — U2 semantics, part 1: the level array handed to the ORP

After `preC`, level `j` holds `nL - m` dummies `0, 1, …` followed by the `m` live records of the
input region (key word cleared), in an order given by the sorting permutation. -/

namespace PerfORAM.Rebuild

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt Circ Finset

variable {w : ℕ}

/-- The input region. -/
def inA (L : RL) (mem : ℕ → Word w) : Fin L.nA → R72 w := readRecs w sR L.nA L.Ub mem

/-- Number of live input records. -/
noncomputable def nLive (L : RL) (mem : ℕ → Word w) : ℕ := (univ.filter fun i => tagv (inA L mem i) = 1).card

def clr0 (r : R72 w) : R72 w := Function.update r 0 (z w)

theorem win1 (X : ℕ) (mem : ℕ → Word w) (i : ℕ) : win sR 1 X mem i 0 = fun k : Fin sR => mem (X + sR * i + k) := by
  funext k; simp [win, rdRec]

theorem srt_spec (n d : ℕ) (mem : ℕ → Word w) :
    Monotone (fun i => keyV' ((srt n d mem i) 0)) := by
  obtain ⟨t⟩ : Nonempty (sortS (w := w) sR n d keyV').Tape := inferInstance
  exact (sortS_spec sR n d (by norm_num) keyV' mem t).2

theorem srt_eq (n d : ℕ) (mem : ℕ → Word w) :
    ∃ τ : Equiv.Perm (Fin n), srt n d mem = readRecs w sR n d mem ∘ τ := ⟨_, rfl⟩

theorem readRecs_pre1 (L : RL) (mem : ℕ → Word w) :
    readRecs w sR L.nA L.Wb (pre1 L mem) = fun i : Fin L.nA => fLive i (fun _ => inA L mem i) := by
  unfold pre1; rw [readRecs_writeRecs]
  funext i; congr 1; funext t; rw [Subsingleton.elim t 0, win1]; rfl

theorem fLive_key (hw : 1 ≤ w) (i : ℕ) (r : R72 w) :
    keyV' (fLive i (fun _ => r) 0) = if tagv r = 1 then 1 else 0 := by
  have h2 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  simp only [fLive, keyV', Function.update_self]
  split_ifs <;> simp [wN_val (show (1:ℕ) < 2 ^ w from h2), wN_val (show (0:ℕ) < 2 ^ w by positivity)]

theorem fLive_ne (i : ℕ) (r : R72 w) (k : Fin sR) (hk : k ≠ 0) : fLive i (fun _ => r) k = r k := by
  simp [fLive, Function.update_of_ne hk]

/-- **Shape of the relabelled level.** There is a permutation `τ` of the input such that level
position `i` holds dummy `i` for `i < nL - m` and the (cleared) live input record `τ(nA - nL + i)`
otherwise. -/
theorem pre_level (hw : 1 ≤ w) (L : RL) (hL : L.Ok) (mem : ℕ → Word w) (hm : nLive L mem ≤ L.nL) :
    ∃ τ : Equiv.Perm (Fin L.nA), ∀ i : Fin L.nL,
      (readRecs w sR L.nL L.Lb (preF L mem) i =
        if (i : ℕ) < L.nL - nLive L mem then dummyRec w i
        else clr0 (inA L mem (τ ⟨L.nA - L.nL + i, by have := hL.hnL; omega⟩))) ∧
      ((i : ℕ) < L.nL - nLive L mem ∨ tagv (inA L mem (τ ⟨L.nA - L.nL + i, by have := hL.hnL; omega⟩)) = 1) := by
  have hnL := hL.hnL; have hW := hL.hW; have hW3 := hL.hW3; have hDP := hL.hDP
  obtain ⟨τ, hτ⟩ := srt_eq L.nA L.Wb (pre1 L mem)
  rw [readRecs_pre1] at hτ
  set S := srt L.nA L.Wb (pre1 L mem) with hS
  have hkey : ∀ p, keyV' (S p 0) = if tagv (inA L mem (τ p)) = 1 then 1 else 0 := by
    intro p; rw [hτ]; exact fLive_key hw (τ p) _
  have hmono : Monotone (fun p => keyV' (S p 0)) := srt_spec _ _ _
  have hcnt : (univ.filter fun p => keyV' (S p 0) = 1).card = nLive L mem := by
    unfold nLive
    have : (univ.filter fun p => keyV' (S p 0) = 1) = (univ.filter fun p => tagv (inA L mem (τ p)) = 1) := by
      ext p; simp only [mem_filter, mem_univ, true_and, hkey]; split_ifs with h <;> simp [h]
    rw [this]
    refine card_bij (fun p _ => τ p) (by intro p hp; simpa using hp) (fun a _ b _ h => τ.injective h) ?_
    intro e he; exact ⟨τ.symm e, by simpa using he, by simp⟩
  have hones : ∀ p, keyV' (S p 0) = 1 ↔ L.nA - nLive L mem ≤ p := by
    intro p
    have := SortFacts.ones_iff (fun p => keyV' (S p 0)) hmono (fun p => by rw [hkey]; split_ifs <;> omega) p
    rw [hcnt] at this; exact this
  refine ⟨τ, fun i => ?_⟩
  have hi := i.2
  set p : Fin L.nA := ⟨L.nA - L.nL + i, by omega⟩ with hp
  -- level `j` after the fills is the relabelled array
  have hL1 : readRecs w sR L.nL L.Lb (preF L mem) i = fRelab i (fun _ => S p) := by
    funext k
    have hk := k.2
    simp only [readRecs, preF, fillF]
    have hlo : L.Lb ≤ L.Lb + sR * i + k := by omega
    have hhi : L.Lb + sR * i + k < L.Lb + sR * L.nL := by
      have : sR * (i : ℕ) + k < sR * L.nL := by simp only [sR] at hk ⊢; omega
      omega
    have hDP1 := hDP.1
    simp only [RL.Lb, RL.nW, sR] at hlo hhi hW hW3 hDP1
    rw [if_neg (by simp only [RL.Lb, sR]; omega), if_neg (by simp only [RL.Lb, sR]; omega),
      if_neg (by simp only [RL.Lb, sR]; omega)]
    unfold pre3
    have := writeRecs_apply_in (pre2 L mem) L.Lb
      (fun i : Fin L.nL => fRelab i (win sR 1 (L.Wb + sR * (L.nA - L.nL)) (pre2 L mem) i)) i k
    rw [this]
    congr 1
    funext t; rw [Subsingleton.elim t 0, win1]
    funext k'
    unfold pre2
    have := writeRecs_apply_in (pre1 L mem) L.Wb (srt L.nA L.Wb (pre1 L mem)) p k'
    rw [show L.Wb + sR * (L.nA - L.nL) + sR * ↑i + ↑k' = L.Wb + sR * ↑p + ↑k' by simp only [hp, sR]; ring]
    exact this
  rw [hL1]
  have hflag : (S p 0).val = 1 ↔ L.nL - nLive L mem ≤ i := by
    have := hones p; simp only [keyV'] at this; rw [this, hp]; simp only; omega
  have hSp : ∀ k : Fin sR, k ≠ 0 → S p k = inA L mem (τ p) k := by
    intro k hk; rw [hτ]; exact fLive_ne (τ p) _ k hk
  unfold fRelab
  by_cases hc : (i : ℕ) < L.nL - nLive L mem
  · rw [if_neg (by rw [hflag]; omega), if_pos hc]; exact ⟨rfl, Or.inl hc⟩
  · rw [if_pos (by rw [hflag]; omega), if_neg hc]
    refine ⟨?_, Or.inr ?_⟩
    · funext k; unfold clr0
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [Function.update_of_ne hk]; exact hSp k hk
    · have h1 := (hflag.mpr (by omega))
      have h2 := hkey p
      simp only [keyV'] at h2
      rw [h1] at h2
      split_ifs at h2 with h3
      exact h3

end PerfORAM.Rebuild

end


-- ===== Solutions.PerfORAM.RbSem2 =====
section

set_option autoImplicit false

/-! # PerfORAM.RbSem2 — U2 semantics, part 2: the routing array (P1)

`post1` builds, in the work region `W`, the array `V`: level records with slot and routing key,
then one message per level record, then the root. -/

namespace PerfORAM.Rebuild

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt Circ Finset

variable {w : ℕ}

def levOf (L : RL) (m : ℕ → Word w) : Fin L.nL → R72 w := readRecs w sR L.nL L.Lb m
def rootOf (L : RL) (m : ℕ → Word w) : R72 w := rdRec sR m L.Rt

/-- The routing array. -/
def V (L : RL) (m : ℕ → Word w) : Fin L.nW → R72 w := fun i =>
  if h : (i : ℕ) < L.nL then fRec L i (fun _ => levOf L m ⟨i, h⟩)
  else if h2 : (i : ℕ) < 2 * L.nL then fMsg L (i - L.nL) (fun _ => levOf L m ⟨i - L.nL, by omega⟩)
  else fRoot L 0 (fun _ => rootOf L m)

/-- A window of one record read from memories that agree on it. -/
theorem win1_congr (X i : ℕ) (m m' : ℕ → Word w) (h : ∀ k < sR, m (X + sR * i + k) = m' (X + sR * i + k)) :
    win sR 1 X m i = win sR 1 X m' i := by
  funext t k; rw [Subsingleton.elim t 0]; simp only [win, rdRec]
  have := h k k.2; simpa using this

theorem win1_lev (L : RL) (m : ℕ → Word w) (i : Fin L.nL) : win sR 1 L.Lb m i = fun _ => levOf L m i := by
  funext t k; rw [Subsingleton.elim t 0]; simp [win, rdRec, levOf, readRecs]

theorem win1_root (L : RL) (m : ℕ → Word w) : win sR 1 L.Rt m 0 = fun _ => rootOf L m := by
  funext t k; rw [Subsingleton.elim t 0]; simp [win, rdRec, rootOf]

theorem readRecs_post1 (L : RL) (hL : L.Ok) (m : ℕ → Word w) :
    readRecs w sR L.nW L.Wb (post1 L m) = V L m := by
  have h1 := hL.hW; have h2 := hL.hW3; have h3 := hL.hRt; have h5 := hL.hnL
  simp only [RL.nW, RL.Lb, sR] at h1 h2 h3 h5
  -- the windows read the original memory
  have ea : ∀ i : Fin L.nL, win sR 1 L.Lb (post1a L m) i = fun _ => levOf L m i := by
    intro i; rw [← win1_lev]; apply win1_congr; intro k hk
    have hi := i.2
    unfold post1a; rw [writeRecs_apply_out]; simp only [RL.Lb, sR] at hk ⊢; omega
  have eb : win sR 1 L.Rt (post1b L m) 0 = fun _ => rootOf L m := by
    rw [← win1_root]; apply win1_congr; intro k hk
    unfold post1b post1a; rw [writeRecs_apply_out, writeRecs_apply_out] <;> simp only [sR] at hk ⊢ <;> omega
  funext i k
  have hi := i.2; have hk := k.2
  simp only [RL.nW] at hi
  simp only [readRecs, V]
  unfold post1
  by_cases hA : (i : ℕ) < 2 * L.nL
  · rw [writeRecs_apply_out _ _ _ _ (Or.inl (by simp only [sR] at hk ⊢; omega))]
    unfold post1b
    by_cases hB : (i : ℕ) < L.nL
    · rw [writeRecs_apply_out _ _ _ _ (Or.inl (by simp only [sR] at hk ⊢; omega)), dif_pos hB]
      unfold post1a
      have := writeRecs_apply_in m L.Wb (fun i : Fin L.nL => fRec L i (win sR 1 L.Lb m i)) ⟨i, hB⟩ k
      simp only at this; rw [this]
      exact congrArg (fun f => fRec L i f k) (win1_lev L m ⟨i, hB⟩)
    · rw [dif_neg hB, dif_pos hA]
      have := writeRecs_apply_in (post1a L m) (L.Wb + sR * L.nL)
        (fun i : Fin L.nL => fMsg L i (win sR 1 L.Lb (post1a L m) i)) ⟨i - L.nL, by omega⟩ k
      simp only at this
      rw [show L.Wb + sR * ↑i + ↑k = L.Wb + sR * L.nL + sR * (↑i - L.nL) + ↑k by
        simp only [sR]; have : (i : ℕ) = L.nL + (i - L.nL) := by omega
        rw [this]; ring_nf; omega]
      rw [this]
      exact congrArg (fun f => fMsg L (i - L.nL) f k) (ea ⟨i - L.nL, by omega⟩)
  · have hi2 : (i : ℕ) = 2 * L.nL := by omega
    rw [dif_neg (by omega), dif_neg hA]
    have := writeRecs_apply_in (post1b L m) (L.Wb + sR * (2 * L.nL))
      (fun i : Fin 1 => fRoot L i (win sR 1 L.Rt (post1b L m) i)) 0 k
    simp only [Fin.val_zero, mul_zero, add_zero] at this
    rw [show L.Wb + sR * ↑i + ↑k = L.Wb + sR * (2 * L.nL) + ↑k by rw [hi2]]
    rw [this, eb]

end PerfORAM.Rebuild

end


-- ===== Solutions.PerfORAM.RbSem3 =====
section

set_option autoImplicit false

/-! # PerfORAM.RbSem3 — U2 semantics, part 3: keys of the routing array (P2)

Hypotheses `PostH` on the level array `y = levOf L m` handed to `postC` (the ORP output): tags 1/2,
dummies are exactly `dslot c` with id `c` (`c < nL - M`), live ids distinct in `[2, IDB)`, root
tag 1 id 1. Then the routing keys `keyN` of `V` are word values and injective below `BIG`. -/

namespace PerfORAM.Rebuild

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt Circ Finset

variable {w : ℕ}

structure PostH (L : RL) (m : ℕ → Word w) (M IDB : ℕ) (dslot : Fin (L.nL - M) → Fin L.nL) : Prop where
  h12 : ∀ p, tagv (levOf L m p) = 1 ∨ tagv (levOf L m p) = 2
  hds : ∀ c, tagv (levOf L m (dslot c)) = 2 ∧ idv (levOf L m (dslot c)) = c
  hdp : ∀ p, tagv (levOf L m p) = 2 → ∃ c, p = dslot c
  hlv : ∀ p, tagv (levOf L m p) = 1 → 2 ≤ idv (levOf L m p) ∧ idv (levOf L m p) < IDB
  hli : ∀ p q, tagv (levOf L m p) = 1 → tagv (levOf L m q) = 1 →
    idv (levOf L m p) = idv (levOf L m q) → p = q
  hrt : tagv (rootOf L m) = 1 ∧ idv (rootOf L m) = 1
  hBIG : L.nL + 4 * IDB + 8 ≤ L.BIG
  hBw : L.BIG < 2 ^ w
  hj : L.j < 2 ^ w

/-- Message key of a level record. -/
def mkey (L : RL) (r : R72 w) : ℕ :=
  if tagv r = 1 then L.nL + 4 * (idv r / 2) + 1 + idv r % 2 else L.BIG

/-- Routing key of entry `e` of `V`. -/
def keyN (L : RL) (m : ℕ → Word w) (e : Fin L.nW) : ℕ :=
  if h : (e : ℕ) < L.nL then rkey L (levOf L m ⟨e, h⟩)
  else if h2 : (e : ℕ) < 2 * L.nL then mkey L (levOf L m ⟨e - L.nL, by omega⟩)
  else L.nL + 4

section
variable {L : RL} {m : ℕ → Word w} {M IDB : ℕ} {dslot : Fin (L.nL - M) → Fin L.nL}

theorem PostH.did (H : PostH L m M IDB dslot) (p : Fin L.nL) (h : tagv (levOf L m p) = 2) :
    idv (levOf L m p) < L.nL - M ∧ p = dslot ⟨idv (levOf L m p), by
      obtain ⟨c, rfl⟩ := H.hdp p h; rw [(H.hds c).2]; exact c.2⟩ := by
  obtain ⟨c, rfl⟩ := H.hdp p h
  have := (H.hds c).2
  refine ⟨by rw [this]; exact c.2, ?_⟩
  congr 1; ext; simp [this]

theorem PostH.rkey_lt (H : PostH L m M IDB dslot) (p : Fin L.nL) :
    rkey L (levOf L m p) < L.BIG := by
  have hB := H.hBIG
  unfold rkey
  rcases H.h12 p with h | h
  · rw [if_neg (by omega), if_pos h]; have := (H.hlv p h).2; omega
  · rw [if_pos h]; have := (H.did p h).1; omega

theorem PostH.mkey_le (H : PostH L m M IDB dslot) (p : Fin L.nL) :
    mkey L (levOf L m p) ≤ L.BIG := by
  have hB := H.hBIG
  unfold mkey; split_ifs with h
  · have := (H.hlv p h).2; have := Nat.div_le_self (idv (levOf L m p)) 2
    have := Nat.mod_lt (idv (levOf L m p)) (show 2 > 0 by norm_num); omega
  · exact le_rfl

theorem PostH.keyN_le (H : PostH L m M IDB dslot) (e : Fin L.nW) : keyN L m e ≤ L.BIG := by
  have hB := H.hBIG
  unfold keyN; split_ifs
  · exact (H.rkey_lt _).le
  · exact H.mkey_le _
  · omega

theorem vkey (H : PostH L m M IDB dslot) (e : Fin L.nW) : (V L m e 0).val = keyN L m e := by
  have hB := H.hBw
  have hle := H.keyN_le e
  unfold keyN at hle ⊢; unfold V
  split_ifs at hle ⊢ with h1 h2
  · simp only [fRec, Function.update_self]; exact wN_val (by omega)
  · simp only [fMsg, msgRec, mkey] at hle ⊢
    split_ifs at hle ⊢ with h3 <;> first | exact wN_val (by omega) | (exfalso; simp_all)
  · simp only [fRoot, Function.update_self]; exact wN_val (by omega)

theorem PostH.info (H : PostH L m M IDB dslot) (p : Fin L.nL) :
    (tagv (levOf L m p) = 2 ∧ rkey L (levOf L m p) = idv (levOf L m p) ∧ idv (levOf L m p) < L.nL - M ∧
      mkey L (levOf L m p) = L.BIG) ∨
    (tagv (levOf L m p) = 1 ∧ rkey L (levOf L m p) = L.nL + 4 * idv (levOf L m p) ∧
      2 ≤ idv (levOf L m p) ∧ idv (levOf L m p) < IDB ∧
      mkey L (levOf L m p) = L.nL + 4 * (idv (levOf L m p) / 2) + 1 + idv (levOf L m p) % 2) := by
  rcases H.h12 p with h | h
  · right; refine ⟨h, by unfold rkey; rw [if_neg (by omega), if_pos h], (H.hlv p h).1, (H.hlv p h).2,
      by unfold mkey; rw [if_pos h]⟩
  · left; refine ⟨h, by unfold rkey; rw [if_pos h], (H.did p h).1, by unfold mkey; rw [if_neg (by omega)]⟩

theorem PostH.lev_lev (H : PostH L m M IDB dslot) (p p' : Fin L.nL)
    (h : rkey L (levOf L m p) = rkey L (levOf L m p')) : p = p' := by
  rcases H.info p with ⟨a1, a2, a3, -⟩ | ⟨a1, a2, a3, -⟩ <;>
    rcases H.info p' with ⟨b1, b2, b3, -⟩ | ⟨b1, b2, b3, -⟩
  · rw [(H.did p a1).2, (H.did p' b1).2]; congr 1; ext; simp only; omega
  · omega
  · omega
  · exact H.hli p p' a1 b1 (by omega)

theorem PostH.lev_msg (H : PostH L m M IDB dslot) (p q : Fin L.nL)
    (h : rkey L (levOf L m p) = mkey L (levOf L m q)) (hb : mkey L (levOf L m q) < L.BIG) : False := by
  rcases H.info p with ⟨a1, a2, a3, -⟩ | ⟨a1, a2, a3, -⟩ <;>
    rcases H.info q with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4, b5⟩ <;> omega

theorem PostH.lev_root (H : PostH L m M IDB dslot) (p : Fin L.nL) : rkey L (levOf L m p) ≠ L.nL + 4 := by
  rcases H.info p with ⟨a1, a2, a3, -⟩ | ⟨a1, a2, a3, -⟩ <;> omega

theorem PostH.msg_msg (H : PostH L m M IDB dslot) (q q' : Fin L.nL)
    (h : mkey L (levOf L m q) = mkey L (levOf L m q')) (hb : mkey L (levOf L m q) < L.BIG) : q = q' := by
  rcases H.info q with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases H.info q' with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4, b5⟩
  · omega
  · omega
  · omega
  · exact H.hli q q' a1 b1 (by omega)

theorem PostH.msg_root (H : PostH L m M IDB dslot) (q : Fin L.nL) (hb : mkey L (levOf L m q) < L.BIG) :
    mkey L (levOf L m q) ≠ L.nL + 4 := by
  rcases H.info q with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ <;> omega

theorem PostH.keyN_inj (H : PostH L m M IDB dslot) (e e' : Fin L.nW) (h : keyN L m e = keyN L m e')
    (hb : keyN L m e < L.BIG) : e = e' := by
  have hW := e.2; have hW' := e'.2; simp only [RL.nW] at hW hW'
  have hB := H.hBIG
  unfold keyN at h hb
  split_ifs at h hb with a1 a2 a1' a2' a1' a2' a1' a2'
  · have := H.lev_lev _ _ h; ext; simpa using congrArg Fin.val this
  · exact (H.lev_msg _ _ h (h ▸ hb)).elim
  · exact (H.lev_root _ h).elim
  · exact (H.lev_msg _ _ h.symm hb).elim
  · have := H.msg_msg _ _ h hb; ext; have := congrArg Fin.val this; simp only at this; omega
  · exact (H.msg_root _ hb h).elim
  · exact (H.lev_root _ h.symm).elim
  · exact (H.msg_root _ (h ▸ hb) h.symm).elim
  · ext; omega


/-- Number of routing keys below `κ`. -/
noncomputable def cnt (L : RL) (m : ℕ → Word w) (κ : ℕ) : ℕ := (univ.filter fun e => keyN L m e < κ).card

theorem PostH.keyN_lt_nL (H : PostH L m M IDB dslot) (e : Fin L.nW) (h : keyN L m e < L.nL) :
    ∃ h1 : (e : ℕ) < L.nL, tagv (levOf L m ⟨e, h1⟩) = 2 ∧ keyN L m e = idv (levOf L m ⟨e, h1⟩) := by
  have hB := H.hBIG
  unfold keyN at h ⊢
  split_ifs at h ⊢ with a1 a2
  · refine ⟨a1, ?_⟩
    rcases H.info ⟨e, a1⟩ with ⟨b1, b2, b3, -⟩ | ⟨b1, b2, b3, -⟩
    · exact ⟨b1, b2⟩
    · omega
  · rcases H.info ⟨e - L.nL, by omega⟩ with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4, b5⟩ <;> omega
  · omega

theorem card_val_lt (K c : ℕ) (hc : c ≤ K) : (univ.filter fun c' : Fin K => (c' : ℕ) < c).card = c := by
  rw [← card_map Fin.valEmbedding]
  have : (univ.filter fun c' : Fin K => (c' : ℕ) < c).map Fin.valEmbedding = range c := by
    ext a; simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨c', h, rfl⟩; exact h
    · intro h; exact ⟨⟨a, by omega⟩, h, rfl⟩
  rw [this, card_range]

/-- Keys below `c ≤ nL - M` are exactly the dummies `0..c-1`. -/
theorem PostH.cnt_dummy (H : PostH L m M IDB dslot) (c : ℕ) (hc : c ≤ L.nL - M) : cnt L m c = c := by
  unfold cnt
  refine Eq.trans ?_ (card_val_lt (L.nL - M) c hc)
  symm
  refine card_bij (fun c' _ => (⟨dslot c', by have := (dslot c').2; simp only [RL.nW]; omega⟩ : Fin L.nW))
    ?_ ?_ ?_
  · intro c' hc'
    simp only [mem_filter, mem_univ, true_and] at hc' ⊢
    have hd := (dslot c').2
    unfold keyN; rw [dif_pos hd]
    rcases H.info (dslot c') with ⟨b1, b2, b3, -⟩ | ⟨b1, b2, b3, -⟩
    · simp only [Fin.eta]; rw [b2, (H.hds c').2]; exact hc'
    · rw [(H.hds c').1] at b1; omega
  · intro a _ b _ hab
    have := congrArg Fin.val hab; simp only at this
    have h2 := congrArg (fun p => idv (levOf L m p)) (Fin.ext this : dslot a = dslot b)
    simp only [(H.hds a).2, (H.hds b).2] at h2
    exact Fin.ext h2
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    obtain ⟨h1, h2, h3⟩ := H.keyN_lt_nL e (by omega)
    refine ⟨⟨idv (levOf L m ⟨e, h1⟩), (H.did _ h2).1⟩, by simp only [mem_filter, mem_univ, true_and]; omega, ?_⟩
    ext; simp only
    rw [← (H.did _ h2).2]

/-- Position of a uniquely keyed entry in a sorted permutation of an array. -/
theorem sorted_at {α : Type} {n : ℕ} (A : Fin n → α) (τ : Equiv.Perm (Fin n)) (k : α → ℕ)
    (hmono : Monotone (k ∘ (A ∘ τ))) (e : Fin n) (huniq : ∀ e', k (A e') = k (A e) → e' = e) :
    ∃ h : (univ.filter fun e' => k (A e') < k (A e)).card < n,
      A (τ ⟨(univ.filter fun e' => k (A e') < k (A e)).card, h⟩) = A e := by
  have hp := SortFacts.pos_eq_card (A ∘ τ) k hmono (τ.symm e) (by
    intro i hi; simp only [Function.comp, Equiv.apply_symm_apply] at hi
    have := huniq _ hi; rw [← this]; simp)
  simp only [Function.comp, Equiv.apply_symm_apply] at hp
  rw [SortFacts.card_lt_perm A k τ] at hp
  refine ⟨by rw [← hp]; exact (τ.symm e).2, ?_⟩
  have : (⟨(univ.filter fun e' => k (A e') < k (A e)).card, by rw [← hp]; exact (τ.symm e).2⟩ : Fin n) =
    τ.symm e := Fin.ext hp.symm
  rw [this]; simp


theorem sorted_pos {α : Type} {n : ℕ} (A : Fin n → α) (τ : Equiv.Perm (Fin n)) (k : α → ℕ)
    (hmono : Monotone (k ∘ (A ∘ τ))) (e : Fin n) (huniq : ∀ e', k (A e') = k (A e) → e' = e) :
    ((τ.symm e : Fin n) : ℕ) = (univ.filter fun e' => k (A e') < k (A e)).card := by
  have hp := SortFacts.pos_eq_card (A ∘ τ) k hmono (τ.symm e) (by
    intro i hi; simp only [Function.comp, Equiv.apply_symm_apply] at hi
    have := huniq _ hi; rw [← this]; simp)
  simp only [Function.comp, Equiv.apply_symm_apply] at hp
  rw [SortFacts.card_lt_perm A k τ] at hp
  exact hp

/-- The sorted routing array. -/
noncomputable def Ssrt (L : RL) (m : ℕ → Word w) : Fin L.nW → R72 w := srt L.nW L.Wb (post1 L m)

theorem Ssrt_eq (L : RL) (hL : L.Ok) (m : ℕ → Word w) :
    ∃ τ : Equiv.Perm (Fin L.nW), Ssrt L m = V L m ∘ τ := by
  obtain ⟨τ, hτ⟩ := srt_eq L.nW L.Wb (post1 L m)
  rw [readRecs_post1 L hL] at hτ; exact ⟨τ, hτ⟩

/-- A uniquely keyed entry of `V` sits at position `cnt (keyN e)` of the sorted array. -/
theorem PostH.S_pos (H : PostH L m M IDB dslot) (τ : Equiv.Perm (Fin L.nW))
    (hτ : Ssrt L m = V L m ∘ τ) (e : Fin L.nW) (hb : keyN L m e < L.BIG) :
    ((τ.symm e : Fin L.nW) : ℕ) = cnt L m (keyN L m e) := by
  have hmono : Monotone ((fun r : R72 w => (r 0).val) ∘ (V L m ∘ τ)) := by
    rw [← hτ]; exact srt_spec _ _ _
  have := sorted_pos (V L m) τ (fun r : R72 w => (r 0).val) hmono e (by
    intro e' h; simp only [vkey H] at h; exact (H.keyN_inj e' e h (h ▸ hb)))
  rw [this]; unfold cnt; simp only [vkey H]

/-! Fields of the entries of `V`. -/

theorem V_lev (L : RL) (m : ℕ → Word w) (e : Fin L.nW) (h : (e : ℕ) < L.nL) (k : Fin sR) (hk0 : k ≠ 0) :
    V L m e k = if k = 7 then wN w e else levOf L m ⟨e, h⟩ k := by
  unfold V; rw [dif_pos h]; simp only [fRec]
  rw [Function.update_of_ne hk0]
  split_ifs with h7
  · subst h7; simp
  · rw [Function.update_of_ne h7]

theorem V_root (L : RL) (m : ℕ → Word w) (e : Fin L.nW) (h : (e : ℕ) = 2 * L.nL) (k : Fin sR) (hk0 : k ≠ 0) :
    V L m e k = rootOf L m k := by
  unfold V; rw [dif_neg (by omega), dif_neg (by omega)]; simp only [fRoot]
  rw [Function.update_of_ne hk0]

theorem V_msg (L : RL) (m : ℕ → Word w) (e : Fin L.nW) (h1 : L.nL ≤ (e : ℕ)) (h2 : (e : ℕ) < 2 * L.nL)
    (k : Fin sR) : V L m e k = msgRec L (e - L.nL) (levOf L m ⟨e - L.nL, by omega⟩) k := by
  unfold V; rw [dif_neg (by omega), dif_pos h2]; rfl

theorem PostH.v4 (H : PostH L m M IDB dslot) : (4 : ℕ) < 2 ^ w := by
  have := H.hBIG; have := H.hBw; omega

/-- Tag of an entry of `V`. -/
theorem PostH.V_tag (H : PostH L m M IDB dslot) (e : Fin L.nW) :
    tagv (V L m e) = if h : (e : ℕ) < L.nL then tagv (levOf L m ⟨e, h⟩)
      else if h2 : (e : ℕ) < 2 * L.nL then (if tagv (levOf L m ⟨e - L.nL, by omega⟩) = 1 then 4 else 0)
      else 1 := by
  have he := e.2; simp only [RL.nW] at he
  have h4 := H.v4
  split_ifs with a1 a2 a3
  · unfold tagv; rw [V_lev L m e a1 1 (by decide), if_neg (by decide)]
  · unfold tagv; rw [V_msg L m e (by omega) a2]; unfold msgRec; rw [if_pos a3]; simp [wN_val h4]
  · unfold tagv; rw [V_msg L m e (by omega) a2]; unfold msgRec; rw [if_neg a3]; simp [z, Word.zero]
  · unfold tagv; rw [V_root L m e (by omega) 1 (by decide)]; exact H.hrt.1


/-- (P3) Position `c < nL - M` of the sorted array holds dummy `c`. -/
theorem PostH.S_dummy (H : PostH L m M IDB dslot) (hL : L.Ok) (c : Fin L.nW) (h2 : (c : ℕ) < L.nL - M) :
    tagv (Ssrt L m c) = 2 ∧ Ssrt L m c 7 = wN w (dslot ⟨c, h2⟩) := by
  obtain ⟨τ, hτ⟩ := Ssrt_eq L hL m
  have hB := H.hBIG
  have hcS : Ssrt L m c = V L m (τ c) := by rw [hτ]; rfl
  have hd := (dslot ⟨c, h2⟩).2
  set e : Fin L.nW := ⟨dslot ⟨c, h2⟩, by simp only [RL.nW]; omega⟩ with he
  have hk : keyN L m e = c := by
    unfold keyN; rw [dif_pos hd]
    rcases H.info (dslot ⟨c, h2⟩) with ⟨b1, b2, -, -⟩ | ⟨b1, -, -, -⟩
    · simp only [he, Fin.eta]; rw [b2, (H.hds _).2]
    · rw [(H.hds _).1] at b1; omega
  have hp := H.S_pos τ hτ e (by rw [hk]; omega)
  rw [hk, H.cnt_dummy c (by omega)] at hp
  have : τ c = e := by
    have : τ.symm e = c := Fin.ext hp
    rw [← this]; simp
  rw [hcS, this, V_lev L m e hd 7 (by decide), if_pos rfl]
  refine ⟨?_, rfl⟩
  unfold tagv; rw [V_lev L m e hd 1 (by decide), if_neg (by decide)]
  exact (H.hds _).1

/-- (P3) Positions `≥ nL - M` hold no dummy. -/
theorem PostH.S_nodummy (H : PostH L m M IDB dslot) (hL : L.Ok) (c : Fin L.nW) (h2 : L.nL - M ≤ (c : ℕ)) :
    tagv (Ssrt L m c) ≠ 2 := by
  obtain ⟨τ, hτ⟩ := Ssrt_eq L hL m
  have hB := H.hBIG
  have hcS : Ssrt L m c = V L m (τ c) := by rw [hτ]; rfl
  intro h1
  rw [hcS, H.V_tag] at h1
  split_ifs at h1 with a1 a2 a3 <;> try omega
  rcases H.info ⟨τ c, a1⟩ with ⟨b1, b2, b3, -⟩ | ⟨b1, -, -, -⟩
  · have hk : keyN L m (τ c) = idv (levOf L m ⟨τ c, a1⟩) := by unfold keyN; rw [dif_pos a1, b2]
    have hp := H.S_pos τ hτ (τ c) (by rw [hk]; omega)
    rw [hk, H.cnt_dummy _ (by omega)] at hp
    simp only [Equiv.symm_apply_apply] at hp
    omega
  · omega

theorem PostH.dp_val (H : PostH L m M IDB dslot) (hL : L.Ok) (c : Fin L.nW) :
    (if tagv (Ssrt L m c) = 2 then Ssrt L m c 7 else z w) =
      if h : (c : ℕ) < L.nL - M then wN w (dslot ⟨c, h⟩) else z w := by
  by_cases h2 : (c : ℕ) < L.nL - M
  · rw [dif_pos h2, if_pos (H.S_dummy hL c h2).1, (H.S_dummy hL c h2).2]
  · rw [dif_neg h2, if_neg (H.S_nodummy hL c (by omega))]

/-! ### (P4) the window-3 pointer update -/

theorem cnt_succ (L : RL) (m : ℕ → Word w) (κ : ℕ) :
    cnt L m (κ + 1) = cnt L m κ + (univ.filter fun e => keyN L m e = κ).card := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1; ext e; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  · rw [disjoint_filter]; intro e _ h1 h2; omega

theorem PostH.card_key_le (H : PostH L m M IDB dslot) (κ : ℕ) (hκ : κ < L.BIG) :
    (univ.filter fun e => keyN L m e = κ).card ≤ 1 := by
  rw [card_le_one]; intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact H.keyN_inj a b (ha.trans hb.symm) (ha ▸ hκ)

theorem PostH.card_key_eq (H : PostH L m M IDB dslot) (e : Fin L.nW) (hκ : keyN L m e < L.BIG) :
    (univ.filter fun e' => keyN L m e' = keyN L m e).card = 1 := by
  have := H.card_key_le _ hκ
  have : 0 < (univ.filter fun e' => keyN L m e' = keyN L m e).card :=
    card_pos.mpr ⟨e, by simp⟩
  omega

/-- The message entry of a live level record `q`. -/
theorem PostH.msg_of (H : PostH L m M IDB dslot) (q : Fin L.nL) (hq : tagv (levOf L m q) = 1) :
    let em : Fin L.nW := ⟨L.nL + q, by simp only [RL.nW]; omega⟩
    keyN L m em = L.nL + 4 * (idv (levOf L m q) / 2) + 1 + idv (levOf L m q) % 2 ∧
    tagv (V L m em) = 4 ∧ idv (V L m em) = idv (levOf L m q) / 2 ∧
    (V L m em 7).val = idv (levOf L m q) % 2 ∧ V L m em 8 = wN w q := by
  intro em
  have hB := H.hBIG; have hBw := H.hBw
  have hlt := (H.hlv q hq).2
  have hq' : (⟨(em : ℕ) - L.nL, by simp only [em]; omega⟩ : Fin L.nL) = q := by ext; simp [em]
  have hm := V_msg L m em (by simp only [em]; omega) (by simp only [em]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold keyN; rw [dif_neg (by simp only [em]; omega), dif_pos (by simp only [em]; omega), hq']
    unfold mkey; rw [if_pos hq]
  · unfold tagv; rw [hm, hq']; unfold msgRec; rw [if_pos hq]; simp [wN_val H.v4]
  · unfold idv; rw [hm, hq']; unfold msgRec; rw [if_pos hq]
    have : idv (levOf L m q) / 2 < 2 ^ w := by
      have := Nat.div_le_self (idv (levOf L m q)) 2; omega
    simp only [sR, idv] at this ⊢; norm_num; exact wN_val this
  · rw [hm, hq']; unfold msgRec; rw [if_pos hq]
    have : idv (levOf L m q) % 2 < 2 ^ w := by
      have := Nat.mod_lt (idv (levOf L m q)) (show 2 > 0 by norm_num); omega
    simp only [sR, idv] at this ⊢; norm_num; exact wN_val this
  · rw [hm]; unfold msgRec; rw [hq', if_pos hq]; simp only [em]; simp [sR]

/-- Every tag-4 entry is the message of a live level record. -/
theorem PostH.msg_hit (H : PostH L m M IDB dslot) (e : Fin L.nW) (h4 : tagv (V L m e) = 4) :
    ∃ q : Fin L.nL, (e : ℕ) = L.nL + q ∧ tagv (levOf L m q) = 1 := by
  have he := e.2; simp only [RL.nW] at he
  rw [H.V_tag] at h4
  split_ifs at h4 with a1 a2 a3
  · rcases H.h12 ⟨e, a1⟩ with h | h <;> omega
  · exact ⟨⟨e - L.nL, by omega⟩, by simp only; omega, a3⟩
  all_goals omega

/-- Tag-1 entries (live level records and the root) are keyed `nL + 4·id`. -/
theorem PostH.owner (H : PostH L m M IDB dslot) (e : Fin L.nW) (h1 : tagv (V L m e) = 1) :
    keyN L m e = L.nL + 4 * idv (V L m e) ∧ 1 ≤ idv (V L m e) ∧ L.nL + 4 * idv (V L m e) + 2 < L.BIG := by
  have he := e.2; simp only [RL.nW] at he
  have hB := H.hBIG
  have ht := H.V_tag e
  rw [h1] at ht
  split_ifs at ht with a1 a2 a3
  · have hid : idv (V L m e) = idv (levOf L m ⟨e, a1⟩) := by
      unfold idv; rw [V_lev L m e a1 2 (by decide), if_neg (by decide)]
    rcases H.info ⟨e, a1⟩ with ⟨b1, -, -, -⟩ | ⟨b1, b2, b3, b4, -⟩
    · omega
    · unfold keyN; rw [dif_pos a1, b2, hid]; omega
  · omega
  · have hid : idv (V L m e) = 1 := by
      unfold idv; rw [V_root L m e (by omega) 2 (by decide)]; exact H.hrt.2
    unfold keyN; rw [dif_neg a1, dif_neg a2, hid]; omega

/-- Target pointer: `(j, slot of child 2b+β)` if that child is live, else `old`. -/
noncomputable def np (L : RL) (m : ℕ → Word w) (b β : ℕ) (old : Word w × Word w) : Word w × Word w :=
  if h : ∃ q : Fin L.nL, tagv (levOf L m q) = 1 ∧ idv (levOf L m q) = 2 * b + β then
    (wN w L.j, wN w ((Classical.choose h : Fin L.nL) : ℕ)) else old

theorem PostH.np_of (H : PostH L m M IDB dslot) (b β : ℕ) (old : Word w × Word w) (q : Fin L.nL)
    (hq : tagv (levOf L m q) = 1 ∧ idv (levOf L m q) = 2 * b + β) :
    np L m b β old = (wN w L.j, wN w q) := by
  have h : ∃ q : Fin L.nL, tagv (levOf L m q) = 1 ∧ idv (levOf L m q) = 2 * b + β := ⟨q, hq⟩
  unfold np; rw [dif_pos h]
  have := Classical.choose_spec h
  rw [H.hli _ _ this.1 hq.1 (this.2.trans hq.2.symm)]


theorem Ssrt_symm (L : RL) (m : ℕ → Word w) (τ : Equiv.Perm (Fin L.nW)) (hτ : Ssrt L m = V L m ∘ τ)
    (e : Fin L.nW) : Ssrt L m (τ.symm e) = V L m e := by rw [hτ]; simp

/-- (P4) The window-3 update of a tag-1 entry sets pointer `β` to the slot of child `2b+β` if it
is live, and keeps it otherwise. -/
theorem PostH.newPtr_eq (H : PostH L m M IDB dslot) (hL : L.Ok) (i : Fin L.nW) (X : Fin 3 → R72 w)
    (hX : ∀ t : Fin 3, ∀ h : (i : ℕ) + t < L.nW, X t = Ssrt L m ⟨i + t, h⟩)
    (htag : tagv (X 0) = 1) (β : ℕ) (hβ : β < 2) (old : Word w × Word w) :
    newPtr L i X β old = np L m (idv (X 0)) β old := by
  obtain ⟨τ, hτ⟩ := Ssrt_eq L hL m
  have hX0 : X 0 = V L m (τ i) := by rw [hX 0 (by simp)]; rw [hτ]; rfl
  rw [hX0] at htag ⊢
  obtain ⟨hk, hb1, hbB⟩ := H.owner (τ i) htag
  set b := idv (V L m (τ i)) with hbdef
  have hpos := H.S_pos τ hτ (τ i) (by omega)
  simp only [Equiv.symm_apply_apply, hk] at hpos
  -- a hit is the message of the live child `2b+β`
  have hit : ∀ t : Fin 3, hits L (i + t) (X t) (V L m (τ i)) β = true →
      ∃ q : Fin L.nL, (tagv (levOf L m q) = 1 ∧ idv (levOf L m q) = 2 * b + β) ∧ X t 8 = wN w q := by
    intro t ht
    simp only [hits, decide_eq_true_eq] at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    have hXt : X t = V L m (τ ⟨i + t, h1⟩) := by rw [hX t h1, hτ]; rfl
    rw [hXt] at h2 h3 h4 ⊢
    obtain ⟨q, hq1, hq2⟩ := H.msg_hit _ h2
    obtain ⟨-, -, m3, m4, m5⟩ := H.msg_of q hq2
    have : τ ⟨i + t, h1⟩ = ⟨L.nL + q, by simp only [RL.nW]; omega⟩ := Fin.ext hq1
    rw [this] at h3 h4 ⊢
    refine ⟨q, ⟨hq2, ?_⟩, m5⟩
    rw [m3] at h3; rw [m4] at h4; rw [← hbdef] at h3
    have := Nat.div_add_mod (idv (levOf L m q)) 2; omega
  unfold newPtr
  rw [hX0]
  simp only [htag, true_and]
  split_ifs with hA hB
  · obtain ⟨q, hq, h8⟩ := hit 1 (by simpa using hA); rw [H.np_of _ _ _ q hq, h8]
  · obtain ⟨q, hq, h8⟩ := hit 2 (by simpa using hB); rw [H.np_of _ _ _ q hq, h8]
  · unfold np; rw [dif_neg]
    rintro ⟨q, hq1, hq2⟩
    obtain ⟨m1, m2, m3, m4, -⟩ := H.msg_of q hq1
    set em : Fin L.nW := ⟨L.nL + q, by simp only [RL.nW]; omega⟩ with hem
    have hq3 : idv (levOf L m q) / 2 = b := by omega
    have hq4 : idv (levOf L m q) % 2 = β := by omega
    rw [hq3, hq4] at m1; rw [hq3] at m3; rw [hq4] at m4
    have hp := H.S_pos τ hτ em (by omega)
    rw [m1] at hp
    have c1 := cnt_succ L m (L.nL + 4 * b)
    rw [show (univ.filter fun e => keyN L m e = L.nL + 4 * b).card = 1 by
      rw [← hk]; exact H.card_key_eq _ (by omega)] at c1
    have c2 := cnt_succ L m (L.nL + 4 * b + 1)
    have c3 := H.card_key_le (L.nL + 4 * b + 1) (by omega)
    -- the message sits at `i + 1` or `i + 2`
    have hpos' : ∃ t : Fin 3, (t = 1 ∨ t = 2) ∧ ((τ.symm em : Fin L.nW) : ℕ) = i + t := by
      rcases (show β = 0 ∨ β = 1 by omega) with h0 | h0 <;> subst h0 <;> (try simp only [Nat.add_zero] at hp)
      · exact ⟨1, Or.inl rfl, by simp only [Fin.val_one]; omega⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp c3 with h0 | h0
        · exact ⟨1, Or.inl rfl, by simp only [Fin.val_one]; omega⟩
        · exact ⟨2, Or.inr rfl, by simp only [Fin.val_two]; omega⟩
    obtain ⟨t, ht, hte⟩ := hpos'
    have hlt : (i : ℕ) + t < L.nW := by rw [← hte]; exact (τ.symm em).2
    have hXt : X t = V L m em := by
      rw [hX t hlt, ← Ssrt_symm L m τ hτ em]; congr 1; exact Fin.ext hte.symm
    have hh : hits L (i + t) (X t) (V L m (τ i)) β = true := by
      simp only [hits, decide_eq_true_eq, hXt]; exact ⟨hlt, m2, by rw [m3], m4⟩
    rcases ht with rfl | rfl
    · exact hA (by simpa using hh)
    · exact hB (by simpa using hh)


/-! ### (P5) the window pass and the restore sort -/

theorem win_post3 (L : RL) (hL : L.Ok) (m : ℕ → Word w) (i t : ℕ) (h : i + t < L.nW) :
    rdRec sR (post3 L m) (L.Wb + sR * i + sR * t) = Ssrt L m ⟨i + t, h⟩ := by
  have h2 := hL.hW3; have h4 := hL.hDP
  funext k
  have hk := k.2
  simp only [rdRec]
  unfold post3
  rw [writeRecs_apply_out _ _ _ _ (Or.inl (by
    have : sR * i + sR * t + k < sR * L.nW := by
      have : sR * (i + t) + k < sR * L.nW := by
        have : i + t + 1 ≤ L.nW := h
        have : sR * (i + t + 1) ≤ sR * L.nW := Nat.mul_le_mul_left _ this
        simp only [sR] at *; omega
      simp only [sR] at *; omega
    simp only [RL.nW, sR] at *; omega))]
  unfold post2
  have := writeRecs_apply_in (post1 L m) L.Wb (srt L.nW L.Wb (post1 L m)) ⟨i + t, h⟩ k
  simp only at this
  rw [show L.Wb + sR * i + sR * t + ↑k = L.Wb + sR * (i + t) + ↑k by ring, this]; rfl

/-- Pointer target of a record (only tag-1 records are updated). -/
noncomputable def ptr (L : RL) (m : ℕ → Word w) (r : R72 w) (β : ℕ) (old : Word w × Word w) : Word w × Word w :=
  if tagv r = 1 then np L m (idv r) β old else old

/-- Final form of a record: key cleared, pointers updated, word 7 set to `w7`. -/
noncomputable def finRec (L : RL) (m : ℕ → Word w) (r : R72 w) (w7 : Word w) : R72 w := fun k =>
  if k.val = 0 then z w
  else if k.val = 3 then (ptr L m r 0 (r 3, r 4)).1
  else if k.val = 4 then (ptr L m r 0 (r 3, r 4)).2
  else if k.val = 5 then (ptr L m r 1 (r 5, r 6)).1
  else if k.val = 6 then (ptr L m r 1 (r 5, r 6)).2
  else if k.val = 7 then w7 else r k

theorem finRec_congr (L : RL) (m : ℕ → Word w) (r r' : R72 w) (w7 : Word w)
    (h : ∀ k : Fin sR, k ≠ 0 → k ≠ 7 → r k = r' k) : finRec L m r w7 = finRec L m r' w7 := by
  have h1 := h 1 (by decide) (by decide); have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide); have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide); have h6 := h 6 (by decide) (by decide)
  have ht : tagv r = tagv r' := by unfold tagv; rw [h1]
  have hi : idv r = idv r' := by unfold idv; rw [h2]
  funext k
  unfold finRec ptr
  rw [ht, hi, h3, h4, h5, h6]
  split_ifs with a b c d e f
  all_goals first | rfl | exact h k (fun hk => by subst hk; simp_all) (fun hk => by subst hk; simp_all)

theorem PostH.newPtr_gen (H : PostH L m M IDB dslot) (hL : L.Ok) (i : Fin L.nW) (X : Fin 3 → R72 w)
    (hX : ∀ t : Fin 3, ∀ h : (i : ℕ) + t < L.nW, X t = Ssrt L m ⟨i + t, h⟩)
    (β : ℕ) (hβ : β < 2) (old : Word w × Word w) :
    newPtr L i X β old = ptr L m (X 0) β old := by
  unfold ptr
  split_ifs with h
  · exact H.newPtr_eq hL i X hX h β hβ old
  · unfold newPtr; rw [if_neg (by tauto), if_neg (by tauto)]

/-- The window-pass output record `i`. -/
noncomputable def Tw (L : RL) (m : ℕ → Word w) (i : Fin L.nW) : R72 w := fWin L i (win sR 3 L.Wb (post3 L m) i)

theorem PostH.Tw_eq (H : PostH L m M IDB dslot) (hL : L.Ok) (i : Fin L.nW) :
    Function.update (Tw L m i) 0 (z w) = finRec L m (Ssrt L m i) (Ssrt L m i 7) ∧
      Tw L m i 0 = wN w (bkey L (Ssrt L m i)) := by
  have hX : ∀ t : Fin 3, ∀ h : (i : ℕ) + t < L.nW, win sR 3 L.Wb (post3 L m) i t = Ssrt L m ⟨i + t, h⟩ := by
    intro t h; exact win_post3 L hL m i t h
  have hX0 : win sR 3 L.Wb (post3 L m) i 0 = Ssrt L m i := by rw [hX 0 (by simp)]; rfl
  refine ⟨?_, by simp [Tw, fWin, hX0]⟩
  funext k
  unfold Tw fWin finRec
  rw [H.newPtr_gen hL i _ hX 0 (by norm_num), H.newPtr_gen hL i _ hX 1 (by norm_num), hX0]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [Function.update_of_ne hk]
    have hk' : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp only [hk', if_false]
    split_ifs <;> first | rfl | (rename_i h7; exact congrArg _ (Fin.ext h7))


def bkV (L : RL) (e : ℕ) : ℕ := if e < L.nL then e else if e = 2 * L.nL then L.nL else L.nL + 1

theorem PostH.bkey_V (H : PostH L m M IDB dslot) (e : Fin L.nW) : bkey L (V L m e) = bkV L e := by
  have he := e.2; simp only [RL.nW] at he
  have hB := H.hBIG; have hBw := H.hBw
  have ht := H.V_tag e
  unfold bkV
  by_cases a1 : (e : ℕ) < L.nL
  · rw [dif_pos a1] at ht; rw [if_pos a1]
    have hid : idv (V L m e) = idv (levOf L m ⟨e, a1⟩) := by
      unfold idv; rw [V_lev L m e a1 2 (by decide), if_neg (by decide)]
    have h7 : (V L m e 7).val = e := by
      rw [V_lev L m e a1 7 (by decide), if_pos rfl]; exact wN_val (by omega)
    unfold bkey
    rcases H.info ⟨e, a1⟩ with ⟨b1, -, -, -⟩ | ⟨b1, -, b3, -, -⟩
    · rw [if_neg (by omega), if_pos (by omega), h7]
    · rw [if_neg (by omega), if_pos (by omega), h7]
  · rw [dif_neg a1] at ht; rw [if_neg a1]
    by_cases a2 : (e : ℕ) < 2 * L.nL
    · rw [dif_pos a2] at ht; rw [if_neg (by omega)]
      unfold bkey
      split_ifs at ht <;> rw [if_neg (by omega), if_neg (by omega)]
    · rw [dif_neg a2] at ht; rw [if_pos (by omega)]
      have hid : idv (V L m e) = 1 := by
        unfold idv; rw [V_root L m e (by omega) 2 (by decide)]; exact H.hrt.2
      unfold bkey; rw [if_pos ⟨ht, hid⟩]

end

end PerfORAM.Rebuild

end


-- ===== Solutions.PerfORAM.RbSem4 =====
section

set_option autoImplicit false

/-! # PerfORAM.RbSem4 — U2 semantics, part 4: restore sort (P5) and the final memory (P6) -/

namespace PerfORAM.Rebuild

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt Circ Finset

variable {w : ℕ}

section
variable {L : RL} {m : ℕ → Word w} {M IDB : ℕ} {dslot : Fin (L.nL - M) → Fin L.nL}

theorem readRecs_post4 (L : RL) (m : ℕ → Word w) : readRecs w sR L.nW L.W3b (post4 L m) = Tw L m := by
  unfold post4; rw [readRecs_writeRecs]; rfl

/-- (P5) After the restore sort, position `p < nL` holds level record `p` and position `nL` the root. -/
theorem PostH.U_at (H : PostH L m M IDB dslot) (hL : L.Ok) (p : ℕ) (hp : p ≤ L.nL) :
    Function.update (srt L.nW L.W3b (post4 L m) ⟨p, by simp only [RL.nW]; omega⟩) 0 (z w) =
      if h : p < L.nL then finRec L m (levOf L m ⟨p, h⟩) (wN w p)
      else finRec L m (rootOf L m) (rootOf L m 7) := by
  have hB := H.hBIG; have hBw := H.hBw
  obtain ⟨τ, hτ⟩ := Ssrt_eq L hL m
  obtain ⟨τ2, hτ2⟩ := srt_eq L.nW L.W3b (post4 L m)
  rw [readRecs_post4] at hτ2
  have hmono : Monotone ((fun r : R72 w => (r 0).val) ∘ (Tw L m ∘ τ2)) := by
    rw [← hτ2]; exact srt_spec _ _ _
  have hk : ∀ i, (Tw L m i 0).val = bkV L (τ i) := by
    intro i
    rw [(H.Tw_eq hL i).2, show Ssrt L m i = V L m (τ i) by rw [hτ]; rfl, H.bkey_V]
    apply wN_val; unfold bkV; split_ifs <;> omega
  set e : Fin L.nW := ⟨if p < L.nL then p else 2 * L.nL, by simp only [RL.nW]; split_ifs <;> omega⟩ with he
  have hbe : bkV L e = p := by simp only [he, bkV]; split_ifs <;> omega
  have hpos := sorted_pos (Tw L m) τ2 (fun r : R72 w => (r 0).val) hmono (τ.symm e) (by
    intro i h; simp only [hk, Equiv.apply_symm_apply, hbe] at h
    have : τ i = e := by
      ext; simp only [he]; unfold bkV at h; split_ifs at h ⊢ <;> omega
    rw [← this]; simp)
  simp only [hk, Equiv.apply_symm_apply, hbe] at hpos
  have hc : (univ.filter fun i => bkV L (τ i) < p).card = p := by
    rw [SortFacts.card_lt_perm (fun e : Fin L.nW => e) (fun e => bkV L e) τ p]
    refine Eq.trans ?_ (card_val_lt L.nW p (by simp only [RL.nW]; omega))
    congr 1; ext e'; simp only [mem_filter, mem_univ, true_and]; unfold bkV; split_ifs <;> omega
  rw [hc] at hpos
  have hU : srt L.nW L.W3b (post4 L m) ⟨p, by simp only [RL.nW]; omega⟩ = Tw L m (τ.symm e) := by
    rw [hτ2]; simp only [Function.comp]; congr 1
    rw [← Equiv.apply_symm_apply τ2 (τ.symm e)]; congr 1; exact Fin.ext hpos.symm
  rw [hU, (H.Tw_eq hL _).1, show Ssrt L m (τ.symm e) = V L m e by rw [hτ]; simp]
  split_ifs with h
  · have hev : (e : ℕ) = p := by simp only [he, if_pos h]
    have he' : (e : ℕ) < L.nL := by omega
    rw [V_lev L m e he' 7 (by decide), if_pos rfl, hev]
    apply finRec_congr
    intro k hk0 hk7
    rw [V_lev L m e he' k hk0, if_neg hk7]
    congr 2
  · have hev : (e : ℕ) = 2 * L.nL := by simp only [he, if_neg h]
    rw [V_root L m e hev 7 (by decide)]
    apply finRec_congr
    intro k hk0 _
    exact V_root L m e hev k hk0

/-! ### (P6) the final memory of the post-phase -/

noncomputable def levF (L : RL) (m : ℕ → Word w) : Fin L.nL → R72 w := fun p => finRec L m (levOf L m p) (wN w p)
noncomputable def rootF (L : RL) (m : ℕ → Word w) : R72 w := finRec L m (rootOf L m) (rootOf L m 7)
def dpF (L : RL) (M : ℕ) (dslot : Fin (L.nL - M) → Fin L.nL) : Fin L.nL → Rec w 1 :=
  fun c _ => if h : (c : ℕ) < L.nL - M then wN w (dslot ⟨c, h⟩) else z w

/-- Memory after the post-phase, before the work regions are zeroed. -/
noncomputable def innerF (L : RL) (m : ℕ → Word w) (M : ℕ) (dslot : Fin (L.nL - M) → Fin L.nL) : ℕ → Word w :=
  writeRecs (writeRecs (writeRecs m L.DPj (dpF L M dslot)) L.Lb (levF L m)) L.Rt (fun _ : Fin 1 => rootF L m)

theorem rd_post5 (L : RL) (m : ℕ → Word w) (p : ℕ) (hp : p < L.nW) (k : Fin sR) :
    post5 L m (L.W3b + sR * p + k) = srt L.nW L.W3b (post4 L m) ⟨p, hp⟩ k := by
  unfold post5; exact writeRecs_apply_in _ _ _ ⟨p, hp⟩ k

theorem PostH.post_level (H : PostH L m M IDB dslot) (hL : L.Ok) :
    postF L m = fillF L.W3b (sR * L.nW) (fillF L.Wb (sR * (L.nW + 2)) (innerF L m M dslot)) := by
  have h1 := hL.hW; have h2 := hL.hW3; have h3 := hL.hRt; have h4 := hL.hDP; have h5 := hL.hnL
  simp only [RL.nW, RL.Lb, sR] at h1 h2 h3 h4 h5
  funext a
  unfold postF fillF
  by_cases hW3 : L.W3b ≤ a ∧ a < L.W3b + sR * L.nW
  · rw [if_pos hW3, if_pos hW3]
  rw [if_neg hW3, if_neg hW3]
  by_cases hW : L.Wb ≤ a ∧ a < L.Wb + sR * (L.nW + 2)
  · rw [if_pos hW, if_pos hW]
  rw [if_neg hW, if_neg hW]
  simp only [RL.nW, sR] at hW hW3
  unfold innerF
  by_cases hR : L.Rt ≤ a ∧ a < L.Rt + sR * 1
  · obtain ⟨i, k, rfl⟩ := region_cases (s := sR) (n := 1) L.Rt a hR
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    unfold post7; rw [writeRecs_apply_in, writeRecs_apply_in]
    have hk := k.2
    have e1 : ∀ k' : Fin sR, post6 L m (L.W3b + sR * L.nL + sR * ((0 : Fin 1) : ℕ) + sR * ((0 : Fin 1) : ℕ) + k') =
        srt L.nW L.W3b (post4 L m) ⟨L.nL, by simp only [RL.nW]; omega⟩ k' := by
      intro k'
      have hk' := k'.2
      unfold post6
      rw [writeRecs_apply_out _ _ _ _ (Or.inr (by simp only [RL.Lb, sR] at hk' ⊢; omega))]
      simp only [Fin.val_zero, mul_zero, add_zero]
      exact rd_post5 L m L.nL _ k'
    have := H.U_at hL L.nL le_rfl
    rw [dif_neg (lt_irrefl _)] at this
    unfold rootF; rw [← this]
    simp only [fClr, win, rdRec]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [Function.update_of_ne hk0, Function.update_of_ne hk0]; exact e1 k
  rw [show post7 L m a = post6 L m a by
    unfold post7; exact writeRecs_apply_out _ _ _ _ (by simp only [sR] at hR ⊢; omega)]
  rw [writeRecs_apply_out _ _ _ _ (by simp only [sR] at hR ⊢; omega)]
  by_cases hLv : L.Lb ≤ a ∧ a < L.Lb + sR * L.nL
  · obtain ⟨p, k, rfl⟩ := region_cases (s := sR) (n := L.nL) L.Lb a hLv
    unfold post6; rw [writeRecs_apply_in, writeRecs_apply_in]
    have hp := p.2
    have := H.U_at hL p (le_of_lt hp)
    rw [dif_pos hp] at this
    unfold levF; simp only [Fin.eta] at this; rw [← this]
    simp only [fClr, win, rdRec]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [Function.update_of_ne hk0, Function.update_of_ne hk0]
      simp only [Fin.val_zero, mul_zero, add_zero]
      exact rd_post5 L m p _ k
  rw [show post6 L m a = post5 L m a by
    unfold post6; exact writeRecs_apply_out _ _ _ _ (by simp only [RL.Lb, sR] at hLv ⊢; omega)]
  rw [writeRecs_apply_out _ _ _ _ (by simp only [RL.Lb, sR] at hLv ⊢; omega)]
  rw [show post5 L m a = post3 L m a by
    unfold post5 post4
    rw [writeRecs_apply_out _ _ _ _ (by simp only [RL.nW, sR] at hW3 ⊢; omega),
      writeRecs_apply_out _ _ _ _ (by simp only [RL.nW, sR] at hW3 ⊢; omega)]]
  by_cases hD : L.DPj ≤ a ∧ a < L.DPj + 1 * L.nL
  · obtain ⟨c, k, rfl⟩ := region_cases (s := 1) (n := L.nL) L.DPj a hD
    unfold post3; rw [writeRecs_apply_in, writeRecs_apply_in]
    have hc := c.2
    have hd := H.dp_val hL ⟨c, by simp only [RL.nW]; omega⟩
    have e2 : win sR 1 L.Wb (post2 L m) c 0 = Ssrt L m ⟨c, by simp only [RL.nW]; omega⟩ := by
      funext k'; simp only [win, rdRec, Fin.val_zero, mul_zero, add_zero]
      unfold post2; exact writeRecs_apply_in _ _ _ ⟨c, _⟩ k'
    simp only [fDP, dpF, e2]
    exact hd
  rw [writeRecs_apply_out _ _ _ _ (by omega)]
  unfold post3
  rw [writeRecs_apply_out _ _ _ _ (by omega)]
  unfold post2 post1 post1b post1a
  rw [writeRecs_apply_out _ _ _ _ (by simp only [RL.nW, sR] at hW ⊢; omega),
    writeRecs_apply_out _ _ _ _ (by simp only [RL.nW, sR] at hW ⊢; omega),
    writeRecs_apply_out _ _ _ _ (by simp only [RL.nW, sR] at hW ⊢; omega),
    writeRecs_apply_out _ _ _ _ (by simp only [RL.nW, sR] at hW ⊢; omega)]


end

end PerfORAM.Rebuild

end


-- ===== Solutions.PerfORAM.RbLaw =====
section

set_option autoImplicit false

/-! # PerfORAM.RbLaw — U2: the full law of the rebuild circuit

`rb_law`: if the ORP circuit `corp` behaves as the perfect ORP on level `j` (hypothesis `hcorp`, supplied
by `MP.orpB`), the final memory of `rb L corp` is distributed as `π ↦ outF L mem π`, `π` uniform:
level `j` slot `p` = `finRec` of the cleared pre-level record `π p`, DP table, root updated, work zeroed. -/

namespace PerfORAM.Rebuild

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt Circ Finset

variable {w : ℕ}

/-- The level array after `preC` (before the ORP). -/
noncomputable def lev0 (L : RL) (mem : ℕ → Word w) : Fin L.nL → R72 w := readRecs w sR L.nL L.Lb (preF L mem)

/-- Memory handed to `postC` for ORP permutation `π`. -/
noncomputable def mπ (L : RL) (mem : ℕ → Word w) (π : Equiv.Perm (Fin L.nL)) : ℕ → Word w :=
  writeRecs (preF L mem) L.Lb (MP.clr (by norm_num : 0 < sR) (lev0 L mem) ∘ ⇑π)

def dslotπ (L : RL) (M : ℕ) (π : Equiv.Perm (Fin L.nL)) : Fin (L.nL - M) → Fin L.nL :=
  fun c => π.symm ⟨c, by omega⟩

/-- Final memory of the rebuild for ORP permutation `π`. -/
noncomputable def outF (L : RL) (mem : ℕ → Word w) (π : Equiv.Perm (Fin L.nL)) : ℕ → Word w :=
  fillF L.W3b (sR * L.nW) (fillF L.Wb (sR * (L.nW + 2)) (innerF L (mπ L mem π) (nLive L mem) (dslotπ L (nLive L mem) π)))

theorem levOf_mπ (L : RL) (mem : ℕ → Word w) (π : Equiv.Perm (Fin L.nL)) (p : Fin L.nL) :
    levOf L (mπ L mem π) p = clr0 (lev0 L mem (π p)) := by
  unfold levOf mπ; rw [readRecs_writeRecs]; rfl

theorem rootOf_mπ (L : RL) (hL : L.Ok) (mem : ℕ → Word w) (π : Equiv.Perm (Fin L.nL)) :
    rootOf L (mπ L mem π) = rootOf L mem := by
  have h1 := hL.hW; have h2 := hL.hW3; have h3 := hL.hRt; have h4 := hL.hDP; have h5 := hL.hnL
  simp only [RL.nW, sR] at h1 h2 h3 h4 h5
  funext k; have hk := k.2
  simp only [rootOf, rdRec, mπ]
  rw [writeRecs_apply_out _ _ _ _ (Or.inl (by simp only [RL.Lb, sR] at hk ⊢; omega))]
  unfold preF fillF
  rw [if_neg (by simp only [sR] at hk ⊢; omega), if_neg (by simp only [sR] at hk ⊢; omega),
    if_neg (by simp only [sR] at hk ⊢; omega)]
  unfold pre3 pre2 pre1
  rw [writeRecs_apply_out _ _ _ _ (Or.inl (by simp only [RL.Lb, sR] at hk ⊢; omega)),
    writeRecs_apply_out _ _ _ _ (Or.inl (by simp only [sR] at hk ⊢; omega)),
    writeRecs_apply_out _ _ _ _ (Or.inl (by simp only [sR] at hk ⊢; omega))]

theorem tagv_clr0 (r : R72 w) : tagv (clr0 r) = tagv r := by
  unfold tagv clr0; rw [Function.update_of_ne (by decide)]
theorem idv_clr0 (r : R72 w) : idv (clr0 r) = idv r := by
  unfold idv clr0; rw [Function.update_of_ne (by decide)]
theorem tagv_dummy (h2 : 2 < 2 ^ w) (c : ℕ) : tagv (dummyRec w c) = 2 := by
  unfold tagv dummyRec; simp [wN_val h2]
theorem idv_dummy (c : ℕ) (hc : c < 2 ^ w) : idv (dummyRec w c) = c := by
  unfold idv dummyRec; simp [sR, wN_val hc]

/-- Input hypotheses of a rebuild. -/
structure RbIn (L : RL) (mem : ℕ → Word w) (IDB : ℕ) : Prop where
  hm : nLive L mem ≤ L.nL
  hlv : ∀ a, tagv (inA L mem a) = 1 → 2 ≤ idv (inA L mem a) ∧ idv (inA L mem a) < IDB
  hli : ∀ a b, tagv (inA L mem a) = 1 → tagv (inA L mem b) = 1 → idv (inA L mem a) = idv (inA L mem b) → a = b
  hrt : tagv (rootOf L mem) = 1 ∧ idv (rootOf L mem) = 1
  hBIG : L.nL + 4 * IDB + 8 ≤ L.BIG
  hBw : L.BIG < 2 ^ w
  hj : L.j < 2 ^ w

theorem postH_of (L : RL) (hL : L.Ok) (mem : ℕ → Word w) (IDB : ℕ) (hin : RbIn L mem IDB)
    (π : Equiv.Perm (Fin L.nL)) :
    PostH L (mπ L mem π) (nLive L mem) IDB (dslotπ L (nLive L mem) π) := by
  have hw : 1 ≤ w := by
    by_contra h; have : w = 0 := by omega
    subst this; have := hin.hBw; have := hin.hBIG; simp at *; omega
  have h2 : 2 < 2 ^ w := by have := hin.hBw; have := hin.hBIG; omega
  have hnw : L.nL < 2 ^ w := by have := hin.hBw; have := hin.hBIG; omega
  obtain ⟨τ, hτ⟩ := pre_level hw L hL mem hin.hm
  set M := nLive L mem with hM
  have hnA := hL.hnL
  let ai : Fin L.nL → Fin L.nA := fun i => τ ⟨L.nA - L.nL + i, by omega⟩
  have hai : ∀ i i', ai i = ai i' → i = i' := by
    intro i i' h; have := congrArg Fin.val (τ.injective h); simp only at this; exact Fin.ext (by omega)
  have hy : ∀ i : Fin L.nL, ((i : ℕ) < L.nL - M ∧ tagv (clr0 (lev0 L mem i)) = 2 ∧
      idv (clr0 (lev0 L mem i)) = i) ∨
      (L.nL - M ≤ (i : ℕ) ∧ tagv (clr0 (lev0 L mem i)) = 1 ∧ tagv (inA L mem (ai i)) = 1 ∧
        idv (clr0 (lev0 L mem i)) = idv (inA L mem (ai i))) := by
    intro i
    obtain ⟨e1, e2⟩ := hτ i
    have e1' : lev0 L mem i = _ := e1
    by_cases hc : (i : ℕ) < L.nL - M
    · left; rw [e1', if_pos hc, tagv_clr0, idv_clr0, tagv_dummy h2, idv_dummy _ (by omega)]
      exact ⟨hc, rfl, rfl⟩
    · right
      rw [e1', if_neg hc, tagv_clr0, idv_clr0, tagv_clr0, idv_clr0]
      have : tagv (inA L mem (ai i)) = 1 := e2.resolve_left hc
      exact ⟨by omega, this, this, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hin.hBIG, hin.hBw, hin.hj⟩
  · intro p; rw [levOf_mπ]; rcases hy (π p) with h | h <;> [right; left] <;> exact h.2.1
  · intro c
    have hc : π (dslotπ L M π c) = ⟨c, by omega⟩ := by simp [dslotπ]
    rw [levOf_mπ, hc]
    rcases hy ⟨c, by omega⟩ with h | h
    · exact ⟨h.2.1, h.2.2⟩
    · simp only at h; omega
  · intro p hp
    rw [levOf_mπ] at hp
    rcases hy (π p) with h | h
    · refine ⟨⟨π p, h.1⟩, ?_⟩; simp [dslotπ]
    · omega
  · intro p hp
    rw [levOf_mπ] at hp ⊢
    rcases hy (π p) with h | h
    · omega
    · rw [h.2.2.2]; exact hin.hlv _ h.2.2.1
  · intro p q hp hq hpq
    simp only [levOf_mπ] at hp hq hpq
    rcases hy (π p) with h | h
    · omega
    rcases hy (π q) with h' | h'
    · omega
    rw [h.2.2.2, h'.2.2.2] at hpq
    have := hin.hli _ _ h.2.2.1 h'.2.2.1 hpq
    exact π.injective (hai _ _ this)
  · rw [rootOf_mπ L hL]; exact hin.hrt

/-- **U2 law.** The final memory of the rebuild of level `j` is `outF L mem π` for a uniform `π`. -/
theorem rb_law (L : RL) (hL : L.Ok) (corp : Circuit (Word w)) (mem : ℕ → Word w) (IDB : ℕ)
    (hin : RbIn L mem IDB)
    (hcorp : RunD corp (runD (preC L) mem) = (PMF.uniformOfFintype (Equiv.Perm (Fin L.nL))).map
      (fun π : Equiv.Perm (Fin L.nL) => writeRecs (runD (preC L) mem) L.Lb (MP.clr (by norm_num : 0 < sR)
        (readRecs w sR L.nL L.Lb (runD (preC L) mem)) ∘ ⇑π))) :
    RunD (rb L corp) mem = (PMF.uniformOfFintype (Equiv.Perm (Fin L.nL))).map (outF L mem) := by
  rw [RunD_rb L corp mem hcorp]
  congr 1
  funext π
  rw [runD_preC L hL, runD_postC L hL]
  exact (postH_of L hL mem IDB hin π).post_level hL

end PerfORAM.Rebuild

end


-- ===== Solutions.PerfORAM.RbPack =====
section

set_option autoImplicit false

/-! # PerfORAM.RbPack — U2 packaged: the rebuild circuit with the perfect ORP plugged in

`rb_exists`: ∃ circuit (arity ≤ 512, samples ≤ 2^w), every address in `{Z} ∪ [Rt, DPj + nL) ∪ Q-window`,
law `RunD c mem = (unif Perm).map (outF L mem)` whenever `RbIn` holds and `Z`, the `Q`-window are zero.
`outF_out`: the rebuild leaves every address outside `[Rt, DPj + nL)` unchanged. -/

namespace PerfORAM.Rebuild

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt Circ Finset

variable {w : ℕ}

theorem addr_passC (gs : List (CG (Word w))) :
    ∀ g ∈ passC gs, ∀ i, ∃ c ∈ gs, g.addr i = c.t ∨ g.addr i ∈ c.src := by
  intro g hg i
  simp only [passC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨c, hc, rfl⟩, hg⟩ := hg
  simp only [cellC, opC, List.mem_singleton] at hg
  subst hg
  refine ⟨c, hc, ?_⟩
  have : (gateOf (c.t :: c.src).dedup (List.nodup_dedup _) _).addr i ∈ (c.t :: c.src).dedup := List.get_mem _ _
  rw [List.mem_dedup, List.mem_cons] at this
  exact this

theorem addr_xformC (s s' wd n X Y : ℕ) (f : ℕ → (Fin wd → Rec w s) → Rec w s') (hs' : 0 < s') :
    ∀ g ∈ xformC s s' wd n X Y f hs', ∀ i,
      (Y ≤ g.addr i ∧ g.addr i < Y + s' * n) ∨ (X ≤ g.addr i ∧ g.addr i < X + s * (n - 1 + wd)) := by
  intro g hg i
  obtain ⟨c, hc, h⟩ := addr_passC _ g hg i
  simp only [List.mem_map, List.mem_range] at hc
  obtain ⟨r, hr, rfl⟩ := hc
  have hq : r / s' < n := (Nat.div_lt_iff_lt_mul hs').2 hr
  rcases h with h | h
  · left; simp only [xg] at h; rw [h]; constructor
    · omega
    · rw [Nat.mul_comm]; omega
  · right; simp only [xg, List.mem_map, List.mem_range] at h
    obtain ⟨k, hk, hk'⟩ := h
    rw [← hk']
    have : s * (r / s') ≤ s * (n - 1) := Nat.mul_le_mul_left _ (by omega)
    have : wd * s = s * wd := Nat.mul_comm _ _
    constructor
    · omega
    · rw [Nat.mul_add]; omega

/-- Gate-wise predicates on appended circuits. -/
theorem all_append {c₁ c₂ : Circuit (Word w)} {P : Gate (Word w) → Prop} (h₁ : ∀ g ∈ c₁, P g)
    (h₂ : ∀ g ∈ c₂, P g) : ∀ g ∈ c₁ ++ c₂, P g := by
  intro g hg; rcases List.mem_append.1 hg with h | h; exacts [h₁ g h, h₂ g h]

/-- Region written or read by the deterministic phases. -/
def inReg (L : RL) (a : ℕ) : Prop := L.Rt ≤ a ∧ a < L.DPj + L.nL

attribute [local irreducible] xformC sortS fillC in
theorem addr_preC (L : RL) (hL : L.Ok) (hA : L.nA ≤ L.nW) : ∀ g ∈ preC (w := w) L, ∀ i, inReg L (g.addr i) := by
  have h1 := hL.hW; have h2 := hL.hW3; have h3 := hL.hRt; have h4 := hL.hDP; have h5 := hL.hnL
  simp only [RL.nW, sR] at h1 h2 h3 h4 h5 hA
  unfold preC inReg
  repeat' apply all_append
  · intro g hg i; have := addr_xformC _ _ _ _ _ _ _ _ g hg i; simp only [sR] at this; omega
  · intro g hg i; have := addr_sortS sR L.nA L.Wb keyV' (by norm_num) g hg i; simp only [sR] at this; omega
  · intro g hg i; have := addr_xformC _ _ _ _ _ _ _ _ g hg i; simp only [RL.Lb, sR] at this; omega
  · intro g hg i; have := fillC_addr _ _ _ g hg i; simp only [sR] at this; omega
  · intro g hg i; have := fillC_addr _ _ _ g hg i; omega
  · intro g hg i; have := fillC_addr _ _ _ g hg i; simp only [sR] at this; omega

attribute [local irreducible] xformC sortS fillC in
theorem addr_postC (L : RL) (hL : L.Ok) : ∀ g ∈ postC (w := w) L, ∀ i, inReg L (g.addr i) := by
  have h1 := hL.hW; have h2 := hL.hW3; have h3 := hL.hRt; have h4 := hL.hDP; have h5 := hL.hnL
  simp only [RL.nW, sR] at h1 h2 h3 h4 h5
  unfold postC inReg
  repeat' apply all_append
  all_goals first
    | (intro g hg i; have := addr_xformC _ _ _ _ _ _ _ _ g hg i; simp only [RL.Lb, RL.nW, sR] at this; omega)
    | (intro g hg i; have := addr_sortS sR _ _ keyV' (by norm_num) g hg i; simp only [RL.nW, sR] at this; omega)
    | (intro g hg i; have := fillC_addr _ _ _ g hg i; simp only [RL.nW, sR] at this; omega)

theorem preF_out (L : RL) (hL : L.Ok) (hA : L.nA ≤ L.nW) (mem : ℕ → Word w) (a : ℕ) (ha : ¬ inReg L a) :
    preF L mem a = mem a := by
  have h1 := hL.hW; have h2 := hL.hW3; have h3 := hL.hRt; have h4 := hL.hDP; have h5 := hL.hnL
  unfold inReg at ha
  simp only [RL.nW, sR] at h1 h2 h3 h4 h5 hA
  unfold preF fillF
  rw [if_neg (by (try simp only [sR]); omega), if_neg (by (try simp only [sR]); omega), if_neg (by (try simp only [sR]); omega)]
  unfold pre3 pre2 pre1
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega)]

theorem outF_out (L : RL) (hL : L.Ok) (hA : L.nA ≤ L.nW) (mem : ℕ → Word w) (π : Equiv.Perm (Fin L.nL))
    (a : ℕ) (ha : ¬ inReg L a) : outF L mem π a = mem a := by
  have h1 := hL.hW; have h2 := hL.hW3; have h3 := hL.hRt; have h4 := hL.hDP; have h5 := hL.hnL
  have ha' := ha
  unfold inReg at ha'
  simp only [RL.nW, sR] at h1 h2 h3 h4 h5
  unfold outF fillF innerF
  rw [if_neg (by (try simp only [RL.nW, sR]); omega), if_neg (by (try simp only [RL.nW, sR]); omega)]
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega),
    writeRecs_apply_out _ _ _ _ (by omega)]
  unfold mπ
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega)]
  exact preF_out L hL hA mem a ha

attribute [local irreducible] xformC sortS fillC in
theorem arity_preC (L : RL) : (preC (w := w) L).MaxArity 512 := by
  unfold preC; repeat' apply all_append
  all_goals first
    | (intro g hg; have := arity_xformC _ _ _ _ _ _ _ _ g hg; simp only [sR] at this; omega)
    | (intro g hg; have := arity_sortS (w := w) sR _ _ keyV' g hg; omega)
    | (intro g hg; have := fillC_arity (W := Word w) _ _ _ g hg; omega)

attribute [local irreducible] xformC sortS fillC in
theorem arity_postC (L : RL) : (postC (w := w) L).MaxArity 512 := by
  unfold postC; repeat' apply all_append
  all_goals first
    | (intro g hg; have := arity_xformC _ _ _ _ _ _ _ _ g hg; simp only [sR] at this; omega)
    | (intro g hg; have := arity_sortS (w := w) sR _ _ keyV' g hg; omega)
    | (intro g hg; have := fillC_arity (W := Word w) _ _ _ g hg; omega)

theorem clog_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.clog 2 a ≤ Nat.clog 2 b := Nat.clog_mono_right 2 h

theorem cost_preC (L : RL) (hA : L.nA ≤ L.nW) :
    (preC (w := w) L).cost ≤ 2 ^ 230 * ((L.nW + 1) * (Nat.clog 2 L.nW + 1)) + (L.DPhi - L.DPlo) := by
  unfold preC
  simp only [Circ.cost_append]
  have e1 := cost_xformC (w := w) sR sR 1 L.nA L.Ub L.Wb fLive (by norm_num)
  have e2 := cost_sortS (w := w) sR L.nA L.Wb keyV'
  have e3 := cost_xformC (w := w) sR sR 1 L.nL (L.Wb + sR * (L.nA - L.nL)) L.Lb fRelab (by norm_num)
  have e4 := fillC_cost (W := Word w) L.Ub (sR * (L.nA - L.nL)) (z w)
  have e5 := fillC_cost (W := Word w) L.DPlo (L.DPhi - L.DPlo) (z w)
  have e6 := fillC_cost (W := Word w) L.Wb (sR * L.nA) (z w)
  have hc := clog_le_of_le hA
  have hnL : L.nL ≤ L.nW := by simp only [RL.nW]; omega
  have p1 : L.nA * Nat.clog 2 L.nA ≤ (L.nW + 1) * (Nat.clog 2 L.nW + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p2 : L.nA ≤ (L.nW + 1) * (Nat.clog 2 L.nW + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have p3 : L.nL ≤ (L.nW + 1) * (Nat.clog 2 L.nW + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  simp only [sR] at e1 e2 e3 e4 e5 e6
  have : 10 ^ 65 * 72 * L.nA * Nat.clog 2 L.nA = 10 ^ 65 * 72 * (L.nA * Nat.clog 2 L.nA) := by ring
  rw [this] at e2
  have h65 : (10 : ℕ) ^ 65 * 72 + 72 * 73 * 2 + 72 * 2 ≤ 2 ^ 230 := by norm_num
  set P := (L.nW + 1) * (Nat.clog 2 L.nW + 1)
  have : 72 * (L.nA - L.nL) ≤ 72 * L.nA := by omega
  nlinarith

theorem cost_postC (L : RL) :
    (postC (w := w) L).cost ≤ 2 ^ 230 * ((L.nW + 1) * (Nat.clog 2 L.nW + 1)) := by
  unfold postC
  simp only [Circ.cost_append]
  have e1 := cost_xformC (w := w) sR sR 1 L.nL L.Lb L.Wb (fRec L) (by norm_num)
  have e2 := cost_xformC (w := w) sR sR 1 L.nL L.Lb (L.Wb + sR * L.nL) (fMsg L) (by norm_num)
  have e3 := cost_xformC (w := w) sR sR 1 1 L.Rt (L.Wb + sR * (2 * L.nL)) (fRoot L) (by norm_num)
  have e4 := cost_sortS (w := w) sR L.nW L.Wb keyV'
  have e5 := cost_xformC (w := w) sR 1 1 L.nL L.Wb L.DPj fDP (by norm_num)
  have e6 := cost_xformC (w := w) sR sR 3 L.nW L.Wb L.W3b (fWin L) (by norm_num)
  have e7 := cost_sortS (w := w) sR L.nW L.W3b keyV'
  have e8 := cost_xformC (w := w) sR sR 1 L.nL L.W3b L.Lb fClr (by norm_num)
  have e9 := cost_xformC (w := w) sR sR 1 1 (L.W3b + sR * L.nL) L.Rt fClr (by norm_num)
  have e10 := fillC_cost (W := Word w) L.Wb (sR * (L.nW + 2)) (z w)
  have e11 := fillC_cost (W := Word w) L.W3b (sR * L.nW) (z w)
  have hnL : L.nL ≤ L.nW := by simp only [RL.nW]; omega
  have p1 : L.nW * Nat.clog 2 L.nW ≤ (L.nW + 1) * (Nat.clog 2 L.nW + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p2 : L.nW + 1 ≤ (L.nW + 1) * (Nat.clog 2 L.nW + 1) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [sR] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have : 10 ^ 65 * 72 * L.nW * Nat.clog 2 L.nW = 10 ^ 65 * 72 * (L.nW * Nat.clog 2 L.nW) := by ring
  rw [this] at e4 e7
  set P := (L.nW + 1) * (Nat.clog 2 L.nW + 1)
  have h65 : (10 : ℕ) ^ 65 * 72 * 2 + 72 * 73 * 8 + 72 * 217 + 72 * 4 ≤ 2 ^ 230 := by norm_num
  nlinarith

set_option exponentiation.threshold 1100 in
/-- **U2 packaged.** The rebuild circuit of level `j` with the linear-space perfect ORP. -/
theorem rb_exists (hC : CompactStmt) (L : RL) (hL : L.Ok) (hA : L.nA ≤ L.nW) (Z Q : ℕ)
    (hZ : Z < L.Rt) (hQ : L.DPj + L.nL ≤ Q) (hn : L.nL < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 512 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1010 * ((L.nW + 1) * (Nat.clog 2 L.nW + 1)) + (L.DPhi - L.DPlo) ∧
      (∀ g ∈ c, ∀ i, g.addr i = Z ∨ inReg L (g.addr i) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + 2 ^ 1000 * sR * L.nL)) ∧
      ∀ (mem : ℕ → Word w) (IDB : ℕ), RbIn L mem IDB → mem Z = Word.zero w →
        (∀ a, Q ≤ a → a < Q + 2 ^ 1000 * sR * L.nL → mem a = Word.zero w) →
        RunD c mem = (PMF.uniformOfFintype (Equiv.Perm (Fin L.nL))).map (outF L mem) := by
  have h1 := hL.hW; have h2 := hL.hW3; have h3 := hL.hRt; have h4 := hL.hDP; have h5 := hL.hnL
  simp only [RL.nW, sR] at h1 h2 h3 h4 h5
  obtain ⟨corp, har, hsm, hcost, haddr, hlaw⟩ := MP.orpB hC w sR Z Q (by norm_num) L.nL hn L.Lb
    (by simp only [RL.Lb, sR]; omega) (by simp only [RL.Lb, sR]; omega)
  refine ⟨rb L corp, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rb
    exact all_append (all_append (arity_preC L) (fun g hg => le_trans (har g hg) (by norm_num))) (arity_postC L)
  · unfold rb
    have hw : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    exact all_append (all_append (fun g hg => by rw [det_preC L g hg]; exact hw) hsm)
      (fun g hg => by rw [det_postC L g hg]; exact hw)
  · unfold rb
    simp only [Circ.cost_append]
    have c1 := cost_preC (w := w) L hA
    have c2 := cost_postC (w := w) L
    have hnL : L.nL ≤ L.nW := by simp only [RL.nW]; omega
    have p1 : L.nL * (Nat.clog 2 L.nL + 1) ≤ (L.nW + 1) * (Nat.clog 2 L.nW + 1) :=
      Nat.mul_le_mul (by omega) (by have := clog_le_of_le hnL; omega)
    have : 2 ^ 1002 * sR * L.nL * (Nat.clog 2 L.nL + 1) = 2 ^ 1002 * sR * (L.nL * (Nat.clog 2 L.nL + 1)) := by ring
    rw [this] at hcost
    simp only [sR] at hcost
    set P := (L.nW + 1) * (Nat.clog 2 L.nW + 1)
    have hk : (2 : ℕ) ^ 230 * 2 + 2 ^ 1002 * 72 ≤ 2 ^ 1010 := by norm_num
    nlinarith
  · unfold rb
    refine all_append (all_append (fun g hg i => Or.inr (Or.inl (addr_preC L hL hA g hg i))) ?_)
      (fun g hg i => Or.inr (Or.inl (addr_postC L hL g hg i)))
    intro g hg i
    rcases haddr g hg i with h | h | h
    · exact Or.inl h
    · right; left; unfold inReg; simp only [RL.Lb, sR] at h ⊢; omega
    · right; right; exact h
  · intro mem IDB hin hZ0 hQ0
    apply rb_law L hL corp mem IDB hin
    apply hlaw
    · rw [runD_preC L hL, preF_out L hL hA mem Z (by unfold inReg; omega)]; exact hZ0
    · intro a ha1 ha2
      rw [runD_preC L hL, preF_out L hL hA mem a (by unfold inReg; omega)]; exact hQ0 a ha1 ha2

end PerfORAM.Rebuild

end


-- ===== Solutions.PerfORAM.Enc =====
section

set_option autoImplicit false

/-! # PerfORAM.Enc — U3a: memory layout and the encoding `enc (s, σ)`

Layout (all fixed given `D, K`; `72`-word records):
* cell `0`: the ORP counter `Z`; root record at `Rt = 1`; unit buffer (= "level 0", `D` records)
  at `Ub = 145`; level `k ∈ [1, K]` (`D·2^k` records) at `lvB k = Ub + 72·D·(2^k − 1)`;
* work regions `Wb`, `W3b` (each `≥ 72·(2·nK + 4)`, `nK = D·2^K`), DP tables `dpB k = DPb + D·(2^k − 2)`,
  compaction scratch window at `Qb = dpB (K+1)` of length `2^1000·72·nK`.
* the rebuild of level `j` uses the layout `RLj j` (input region = unit + levels `1..j`).

Records in a full level `k`, slot `p`, element `e = σ_k⁻¹ p`: consumed (`tag 3`, rest `0`) if the slot
is revealed; else live record of block `(ids k)[e]` if `e < |ids k|`; else dummy `e − |ids k|`.
Live record of `b` at slot `p`: word 1 = 1, 2 = b, (3,4)/(5,6) = pointer (level, slot) of child
`2b`/`2b+1` (`(0,0)` if never written), 7 = p, 8..71 = data (leaf blocks), word 0 = 0.
Dummy `c` at slot `p`: word 1 = 2, 2 = c, 7 = p. DP table of level `k`: `DP_k[c] = σ_k(|ids k| + c)`. -/

namespace PerfORAM.Enc

open OblivRAM Abs Rebuild OblivRAMLib.CExt

variable {w N : ℕ} (D K : ℕ)

/-! ### Layout -/

def Rt : ℕ := 1
def Ub : ℕ := 145
def lvB (k : ℕ) : ℕ := Ub + 72 * (D * (2 ^ k - 1))
def nK : ℕ := D * 2 ^ K
def Wb : ℕ := lvB D (K + 1) + 72
def W3b : ℕ := Wb D K + 72 * (2 * nK D K + 4)
def DPb : ℕ := W3b D K + 72 * (2 * nK D K + 1)
def dpB (k : ℕ) : ℕ := DPb D K + D * (2 ^ k - 2)
def Qb : ℕ := dpB D K (K + 1)
def memEnd : ℕ := Qb D K + 2 ^ 1000 * 72 * nK D K
def IDB : ℕ := 2 ^ (D + 1)

/-- Layout of the rebuild of level `j`. -/
def RLj (j : ℕ) : RL where
  j := j
  nA := D * (2 ^ (j + 1) - 1)
  nL := D * 2 ^ j
  Ub := Ub
  Wb := Wb D K
  W3b := W3b D K
  Rt := Rt
  DPj := dpB D K j
  DPlo := DPb D K
  DPhi := dpB D K j
  BIG := D * 2 ^ j + 4 * IDB D + 8

theorem two_pow_succ_sub (j : ℕ) : 2 ^ (j + 1) - 1 = (2 ^ j - 1) + 2 ^ j := by
  have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_succ]; omega

theorem RLj_Lb (j : ℕ) : (RLj D K j).Lb = lvB D j := by
  simp only [RL.Lb, RLj, lvB, sR]
  rw [two_pow_succ_sub, Nat.mul_add, Nat.add_sub_cancel]

theorem RLj_ok (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K) : (RLj D K j).Ok := by
  have p1 : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hjK
  have p2 : 2 ^ (j + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p3 : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
  have p4 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have p5 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have q1 : D * 2 ^ j ≤ D * 2 ^ K := Nat.mul_le_mul_left _ p1
  have q2 : D * (2 ^ (j + 1) - 1) ≤ D * (2 ^ (K + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
  have q3 : D * 2 ^ j ≤ D * (2 ^ (j + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
  have q4 : D * (2 ^ j - 2) ≤ D * (2 ^ j - 2) := le_refl _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [RLj] using q3
  · simp only [RLj, Wb, lvB, sR]; omega
  · simp only [RLj, W3b, RL.nW, nK, sR]; omega
  · simp [RLj, Rt, Ub, sR]
  · simp only [RLj, DPb, dpB, RL.nW, nK, sR]; refine ⟨by omega, by omega, le_refl _⟩

/-! ### Records -/

section rec
variable {D K}

/-- Slot of element `e` of level `k` under `σ` (`0` out of range). -/
def slotOf (σ : Hid (nn D K)) (k e : ℕ) : ℕ :=
  if h : k < K + 1 ∧ e < D * 2 ^ k then (σ ⟨k, h.1⟩ ⟨e, h.2⟩).val else 0

/-- Element in slot `p` of level `k` under `σ`. -/
def elemOf (σ : Hid (nn D K)) (k p : ℕ) : ℕ :=
  if h : k < K + 1 ∧ p < D * 2 ^ k then ((σ ⟨k, h.1⟩).symm ⟨p, h.2⟩).val else 0

variable (s : St w N D K) (σ : Hid (nn D K))

/-- Pointer to block `c` (`(0,0)` if never written). -/
def ptrOf (c : ℕ) : ℕ × ℕ :=
  if s.loc c = 0 then (0, 0) else (s.loc c, slotOf σ (s.loc c) ((s.ids (s.loc c)).idxOf c))

/-- Data word `i` of block `b` (leaf blocks `b ≥ 2^D`; logical address `64(b − 2^D) + i`). -/
def datW (b i : ℕ) : Word w :=
  if h : 2 ^ D ≤ b ∧ 64 * (b - 2 ^ D) + i < N then s.dat ⟨64 * (b - 2 ^ D) + i, h.2⟩ else Word.zero w

/-- Live record of block `b` with word 7 = `p`. -/
def liveRec (b p : ℕ) : R72 w := fun k =>
  if k.val = 1 then wN w 1 else if k.val = 2 then wN w b
  else if k.val = 3 then wN w (ptrOf s σ (2 * b)).1 else if k.val = 4 then wN w (ptrOf s σ (2 * b)).2
  else if k.val = 5 then wN w (ptrOf s σ (2 * b + 1)).1 else if k.val = 6 then wN w (ptrOf s σ (2 * b + 1)).2
  else if k.val = 7 then wN w p else if 8 ≤ k.val then datW s b (k.val - 8) else z w

variable (w) in
def dumRec (c p : ℕ) : R72 w := fun k =>
  if k.val = 1 then wN w 2 else if k.val = 2 then wN w c else if k.val = 7 then wN w p else z w

variable (w) in
def conRec : R72 w := fun k => if k.val = 1 then wN w 3 else z w

/-- Slot `p` of level `k` revealed. -/
def revd (k p : ℕ) : Prop := ∃ x ∈ s.R, x.1.val = k ∧ x.2.2 = p

open Classical in
/-- Content of slot `p` of a full level `k`. -/
noncomputable def slotRec (k p : ℕ) : R72 w :=
  if revd s k p then conRec w
  else if elemOf σ k p < (s.ids k).length then liveRec s σ ((s.ids k).getD (elemOf σ k p) 0) p
  else dumRec w (elemOf σ k p - (s.ids k).length) p

/-- The root record (after the first access). -/
def rootRec : R72 w := fun k =>
  if k.val = 1 then wN w 1 else if k.val = 2 then wN w 1
  else if k.val = 3 then wN w (ptrOf s σ 2).1 else if k.val = 4 then wN w (ptrOf s σ 2).2
  else if k.val = 5 then wN w (ptrOf s σ 3).1 else if k.val = 6 then wN w (ptrOf s σ 3).2
  else z w

/-- DP entry `c` of a full level `k`. -/
def dpW (k c : ℕ) : Word w :=
  if c + (s.ids k).length < D * 2 ^ k then wN w (slotOf σ k ((s.ids k).length + c)) else z w

end rec

/-! ### Address decoding -/

/-- Level of a record index `x` (counted from `Ub`): `x ∈ [D(2^k − 1), D(2^(k+1) − 1))`. -/
def lvOf (x : ℕ) : ℕ := Nat.log 2 (x / D + 1)

/-- DP table of an offset `y` (counted from `DPb`): `y ∈ [D(2^k − 2), D(2^(k+1) − 2))`. -/
def dpOf (y : ℕ) : ℕ := Nat.log 2 (y / D + 2)

theorem lvOf_eq (hD : 1 ≤ D) (k p : ℕ) (hp : p < D * 2 ^ k) : lvOf D (D * (2 ^ k - 1) + p) = k := by
  unfold lvOf
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e : (D * (2 ^ k - 1) + p) / D = (2 ^ k - 1) + p / D := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega)]; ring
  have hpd : p / D < 2 ^ k := Nat.div_lt_of_lt_mul hp
  rw [e]
  generalize p / D = q at hpd ⊢
  rw [ Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  constructor
  · omega
  · rw [pow_succ]; omega

theorem dpOf_eq (hD : 1 ≤ D) (k c : ℕ) (hk : 1 ≤ k) (hc : c < D * 2 ^ k) : dpOf D (D * (2 ^ k - 2) + c) = k := by
  unfold dpOf
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have e : (D * (2 ^ k - 2) + c) / D = (2 ^ k - 2) + c / D := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega)]; ring
  have hcd : c / D < 2 ^ k := Nat.div_lt_of_lt_mul hc
  rw [e]
  generalize c / D = q at hcd ⊢
  rw [ Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  constructor
  · omega
  · rw [pow_succ]; omega

/-! ### The encoding -/

section enc
variable {D K} (s : St w N D K) (init : Bool) (σ : Hid (nn D K))

open Classical in
/-- Memory of the state `s` (`init` = at least one access done) with hidden permutations `σ`. -/
noncomputable def encM : Mem w := fun a =>
  if h : Rt ≤ a ∧ a < Rt + 72 then (if init then rootRec s σ ⟨a - Rt, by simp only [sR, Rt] at h ⊢; omega⟩ else z w)
  else if lvB D 1 ≤ a ∧ a < lvB D (K + 1) then
    (let x := (a - Ub) / 72
     let k := lvOf D x
     if full s k then slotRec s σ k (x - D * (2 ^ k - 1)) ⟨(a - Ub) % 72, Nat.mod_lt _ (by norm_num)⟩ else z w)
  else if dpB D K 1 ≤ a ∧ a < dpB D K (K + 1) then
    (let y := a - DPb D K
     let k := dpOf D y
     if full s k then dpW s σ k (y - D * (2 ^ k - 2)) else z w)
  else z w

end enc

section read
variable {D K} (s : St w N D K) (init : Bool) (σ : Hid (nn D K))

theorem lvB_mono {k k' : ℕ} (h : k ≤ k') : lvB D k ≤ lvB D k' := by
  unfold lvB
  have : 2 ^ k ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) h
  have : D * (2 ^ k - 1) ≤ D * (2 ^ k' - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem lvB_succ (k : ℕ) : lvB D (k + 1) = lvB D k + 72 * (D * 2 ^ k) := by
  unfold lvB; rw [two_pow_succ_sub, Nat.mul_add]; ring

theorem dpB_succ (k : ℕ) (hk : 1 ≤ k) : dpB D K (k + 1) = dpB D K k + D * 2 ^ k := by
  unfold dpB
  have : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [pow_succ, show 2 ^ k * 2 - 2 = (2 ^ k - 2) + 2 ^ k by omega, Nat.mul_add]; ring

open Classical in
theorem encM_lv (hD : 1 ≤ D) (k p i : ℕ) (hk : 1 ≤ k) (hkK : k ≤ K) (hp : p < D * 2 ^ k) (hi : i < 72) :
    encM s init σ (lvB D k + 72 * p + i) =
      if full s k then slotRec s σ k p ⟨i, hi⟩ else z w := by
  have hm := lvB_mono (D := D) (show 1 ≤ k from hk)
  have hm2 := lvB_mono (D := D) (show k + 1 ≤ K + 1 by omega)
  have hs := lvB_succ (D := D) k
  have hU : Ub ≤ lvB D 1 := by unfold lvB Ub; omega
  have h145 : 145 ≤ lvB D 1 := by unfold lvB Ub; omega
  unfold encM
  rw [dif_neg (by unfold Rt; omega), if_pos (by constructor <;> nlinarith)]
  have ex : (lvB D k + 72 * p + i - Ub) / 72 = D * (2 ^ k - 1) + p := by
    unfold lvB; rw [show Ub + 72 * (D * (2 ^ k - 1)) + 72 * p + i - Ub = i + 72 * (D * (2 ^ k - 1) + p) by omega,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hi, zero_add]
  have ei : (lvB D k + 72 * p + i - Ub) % 72 = i := by
    unfold lvB; rw [show Ub + 72 * (D * (2 ^ k - 1)) + 72 * p + i - Ub = i + 72 * (D * (2 ^ k - 1) + p) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  simp only [ex, lvOf_eq D hD k p hp, Nat.add_sub_cancel_left]
  by_cases hf : full s k
  · rw [if_pos hf, if_pos hf]; exact congrArg (slotRec s σ k p) (Fin.ext ei)
  · rw [if_neg hf, if_neg hf]

theorem encM_unit (p i : ℕ) (hp : p < D) (hi : i < 72) : encM s init σ (Ub + 72 * p + i) = z w := by
  have hU : Ub + 72 * D ≤ lvB D 1 := by unfold lvB; rw [pow_one, show 2 - 1 = 1 from rfl, Nat.mul_one]
  unfold encM
  rw [dif_neg (by unfold Rt Ub; omega), if_neg (by omega)]
  have : ¬ (dpB D K 1 ≤ Ub + 72 * p + i ∧ Ub + 72 * p + i < dpB D K (K + 1)) := by
    have h1 := lvB_mono (D := D) (show 1 ≤ K + 1 by omega)
    unfold dpB DPb W3b Wb at *; omega
  rw [if_neg this]

theorem encM_root (i : ℕ) (hi : i < 72) :
    encM s init σ (Rt + i) = if init then rootRec s σ ⟨i, hi⟩ else z w := by
  unfold encM
  rw [dif_pos (by unfold Rt; omega)]
  congr 2; simp

open Classical in
theorem encM_dp (hD : 1 ≤ D) (k c : ℕ) (hk : 1 ≤ k) (hkK : k ≤ K) (hc : c < D * 2 ^ k) :
    encM s init σ (dpB D K k + c) = if full s k then dpW s σ k c else z w := by
  have h1 := lvB_mono (D := D) (show 1 ≤ K + 1 by omega)
  have hpk : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hkK
  have hd2 : dpB D K (K + 1) = dpB D K k + D * (2 ^ (K + 1) - 2 ^ k) := by
    unfold dpB
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have : 2 ^ k ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.add_assoc, ← Nat.mul_add]; congr 2; omega
  have hlt : D * 2 ^ k ≤ D * (2 ^ (K + 1) - 2 ^ k) := Nat.mul_le_mul_left _ (by rw [pow_succ]; omega)
  have hd1 : dpB D K 1 ≤ dpB D K k := by
    unfold dpB
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have : D * (2 ^ 1 - 2) ≤ D * (2 ^ k - 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hb : lvB D (K + 1) < dpB D K 1 := by unfold dpB DPb W3b Wb; omega
  unfold encM
  rw [dif_neg (by unfold Rt; unfold lvB Ub at hb; omega), if_neg (by omega), if_pos (by omega)]
  simp only
  have ey : dpB D K k + c - DPb D K = D * (2 ^ k - 2) + c := by unfold dpB; omega
  rw [ey, dpOf_eq D hD k c hk hc, Nat.add_sub_cancel_left]

end read

end PerfORAM.Enc

end


-- ===== Solutions.OblivRAMLib.Basic =====
section

/-! # OblivRAMLib.Basic — PMF/support lemmas for `Machine.run`, `realRun`, experiments, `Close`. -/

namespace OblivRAMLib

open OblivRAM

variable {w K N : ℕ}

/-! ## `Close` -/

theorem close_zero_eq {α : Type*} {p q : PMF α} (h : Close p q 0) : p = q := by
  ext x
  have hx := h {x}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hx
  have : (p x).toReal = (q x).toReal := by
    have := abs_nonpos_iff.mp hx; linarith
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p x) (PMF.apply_ne_top q x)).mp this

theorem close_refl {α : Type*} (p : PMF α) {ε : ℝ} (hε : 0 ≤ ε) : Close p p ε := by
  intro E; simpa using hε

theorem close_of_eq {α : Type*} {p q : PMF α} (h : p = q) {ε : ℝ} (hε : 0 ≤ ε) : Close p q ε :=
  h ▸ close_refl p hε

theorem close_mono {α : Type*} {p q : PMF α} {ε ε' : ℝ} (h : Close p q ε) (hε : ε ≤ ε') :
    Close p q ε' := fun E => (h E).trans hε

theorem close_symm {α : Type*} {p q : PMF α} {ε : ℝ} (h : Close p q ε) : Close q p ε := by
  intro E; rw [abs_sub_comm]; exact h E

theorem close_trans {α : Type*} {p q r : PMF α} {ε δ : ℝ} (h1 : Close p q ε) (h2 : Close q r δ) :
    Close p r (ε + δ) := by
  intro E
  calc _ = |((p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal)
            + ((q.toOuterMeasure E).toReal - (r.toOuterMeasure E).toReal)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (h1 E) (h2 E)

/-! ## `Machine.run` equations -/

namespace Machine

theorem run_zero (M : Machine w K) (O : Oracle w) (r : Regs w K) (m : Mem w) :
    M.run O 0 r m = PMF.pure none := rfl

theorem run_succ_halt (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    (h : M.step r = .halt) : M.run O (f + 1) r m = PMF.pure (some (r, m, [])) := by
  simp [Machine.run, h]

theorem run_succ_read (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {nx : Word w → Regs w K} (h : M.step r = .read a nx) :
    M.run O (f + 1) r m =
      (M.run O f (nx (m a)) m).map (Option.map fun x => (x.1, x.2.1, (false, a) :: x.2.2)) := by
  rw [Machine.run, h]

theorem run_succ_write (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {v : Word w} {nx : Regs w K} (h : M.step r = .write a v nx) :
    M.run O (f + 1) r m =
      (M.run O f nx (Function.update m a v)).map
        (Option.map fun x => (x.1, x.2.1, (true, a) :: x.2.2)) := by
  rw [Machine.run, h]

theorem run_succ_query (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {x : Fin 3 → Word w} {nx : Word w → Regs w K} (h : M.step r = .query x nx) :
    M.run O (f + 1) r m = M.run O f (nx (O x)) m := by
  rw [Machine.run, h]

theorem run_succ_sample (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {k : ℕ} {hk : 0 < k} {nx : Fin k → Regs w K} (h : M.step r = .sample k hk nx) :
    M.run O (f + 1) r m =
      haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (PMF.uniformOfFintype (Fin k)).bind fun i => M.run O f (nx i) m := by
  rw [Machine.run, h]

/-- A one-way skip (`sample 1`) is a deterministic register update that costs fuel but no trace. -/
theorem run_succ_skip (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {hk : 0 < 1} {nx : Fin 1 → Regs w K} (h : M.step r = .sample 1 hk nx) :
    M.run O (f + 1) r m = M.run O f (nx 0) m := by
  rw [run_succ_sample M O f r m h]
  have : PMF.uniformOfFintype (Fin 1) = PMF.pure 0 := by
    ext i; fin_cases i; simp
  rw [this, PMF.pure_bind]

/-- Halting states: every completed run ends in a register file whose step is `halt`. -/
theorem halt_of_mem_support (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ (M.run O f r m).support → M.step r' = .halt := by
  intro f
  induction f with
  | zero => intro r m r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r m r' m' t h
    unfold Machine.run at h
    split at h
    · next hs => simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact hs
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.1]; exact ih _ _ x.1 x.2.1 x.2.2 hx
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.1]; exact ih _ _ x.1 x.2.1 x.2.2 hx
    · simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hi⟩ := h
      exact ih _ _ _ _ _ hi
    · exact ih _ _ _ _ _ h

/-- The trace of a completed run is shorter than the fuel. -/
theorem trace_length_lt (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ (M.run O f r m).support → t.length < f := by
  intro f
  induction f with
  | zero => intro r m r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r m r' m' t h
    unfold Machine.run at h
    split at h
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.2.2]; have := ih _ _ x.1 x.2.1 x.2.2 hx; simp; omega
    · simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      cases x with
      | none => simp at hx'
      | some x =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rw [← hx'.2.2]; have := ih _ _ x.1 x.2.1 x.2.2 hx; simp; omega
    · simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hi⟩ := h
      have := ih _ _ _ _ _ hi; omega
    · have := ih _ _ _ _ _ h; omega

/-- Fuel monotonicity: once a run surely halts within `f` operations, more fuel changes nothing. -/
theorem run_mono (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w), none ∉ (M.run O f r m).support →
      ∀ f', f ≤ f' → M.run O f' r m = M.run O f r m := by
  intro f
  induction f with
  | zero => intro r m h; simp [Machine.run] at h
  | succ f ih =>
    intro r m h f' hf'
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hfg : f ≤ g := by omega
    cases hs : M.step r with
    | halt => rw [run_succ_halt M O _ r m hs, run_succ_halt M O _ r m hs]
    | read a nx =>
      rw [run_succ_read M O _ r m hs] at h ⊢
      rw [run_succ_read M O _ r m hs, ih _ _ (by
        intro hn; apply h
        simp only [PMF.support_map, Set.mem_image]
        exact ⟨none, hn, rfl⟩) g hfg]
    | write a v nx =>
      rw [run_succ_write M O _ r m hs] at h ⊢
      rw [run_succ_write M O _ r m hs, ih _ _ (by
        intro hn; apply h
        simp only [PMF.support_map, Set.mem_image]
        exact ⟨none, hn, rfl⟩) g hfg]
    | sample k hk nx =>
      rw [run_succ_sample M O _ r m hs] at h ⊢
      rw [run_succ_sample M O _ r m hs]
      congr 1; funext i
      exact ih _ _ (by
        intro hn; apply h
        simp only [PMF.mem_support_bind_iff]
        exact ⟨i, by simp, hn⟩) g hfg
    | query x nx =>
      rw [run_succ_query M O _ r m hs] at h ⊢
      rw [run_succ_query M O _ r m hs]
      exact ih _ _ h g hfg

end Machine

/-! ## `realRun` and the experiments -/

theorem realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N) (T : ℕ)
    (r : Regs w K) (m : Mem w) (h : Hist w) :
    realRun M fuel O A (T + 1) r m h =
      (M.run O fuel (setIn r (A h).encode) m).bind fun
        | none => PMF.pure none
        | some (r', mem', tr) => realRun M fuel O A T r' mem' (h ++ [(r' 0, tr)]) := rfl

theorem mem_support_realRun_succ (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w) :
    some h' ∈ (realRun M fuel O A (T + 1) r m h).support ↔
      ∃ r' m' tr, some (r', m', tr) ∈ (M.run O fuel (setIn r (A h).encode) m).support ∧
        some h' ∈ (realRun M fuel O A T r' m' (h ++ [(r' 0, tr)])).support := by
  rw [realRun_succ, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨x, hx, hx'⟩
    rcases x with _ | ⟨r', m', tr⟩
    · simp at hx'
    · exact ⟨r', m', tr, hx, hx'⟩
  · rintro ⟨r', m', tr, hx, hx'⟩
    exact ⟨_, hx, hx'⟩

theorem mem_support_realRun_zero (M : Machine w K) (fuel : ℕ) (O : Oracle w) (A : Adversary w N)
    (r : Regs w K) (m : Mem w) (h : Hist w) (x : Option (Hist w)) :
    x ∈ (realRun M fuel O A 0 r m h).support ↔ x = some h := by
  simp [realRun]

/-- Histories only grow: every completed history extends the starting one. -/
theorem prefix_of_mem_support_realRun (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (A : Adversary w N) : ∀ (T : ℕ) (r : Regs w K) (m : Mem w) (h h' : Hist w),
      some h' ∈ (realRun M fuel O A T r m h).support → h <+: h' ∧ h'.length = h.length + T := by
  intro T
  induction T with
  | zero => intro r m h h' hh; rw [mem_support_realRun_zero] at hh; cases hh; simp
  | succ T ih =>
    intro r m h h' hh
    obtain ⟨r', m', tr, -, hh⟩ := (mem_support_realRun_succ _ _ _ _ _ _ _ _ _).mp hh
    obtain ⟨h1, h2⟩ := ih _ _ _ _ hh
    refine ⟨(List.prefix_append _ _).trans h1, ?_⟩
    simp at h2; omega

theorem mem_support_realExp (M : Machine w K) (fuel : ℕ) (A : Adversary w N) (T : ℕ)
    (x : Option (Hist w)) :
    x ∈ (realExp M fuel A T).support ↔
      ∃ O, x ∈ (realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) []).support := by
  simp [realExp]

theorem mem_support_idealExp (Sim : ℕ → PMF (List Trace)) (A : Adversary w N) (T : ℕ)
    (x : Option (Hist w)) :
    x ∈ (idealExp Sim A T).support ↔
      ∃ S ∈ (Sim T).support,
        x = some (idealRun A (fun i => S.getD i []) T (fun _ => Word.zero w) []) := by
  simp only [idealExp, PMF.support_map, Set.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩; exact ⟨S, hS, rfl⟩

/-- `idealRun` only reads the simulated traces at indices `h.length, …, h.length + T - 1`. -/
theorem idealRun_congr (A : Adversary w N) :
    ∀ (T : ℕ) (S S' : ℕ → Trace) (D : Fin N → Word w) (h : Hist w),
      (∀ i, h.length ≤ i → i < h.length + T → S i = S' i) →
        idealRun A S T D h = idealRun A S' T D h := by
  intro T
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro S S' D h hS
    simp only [idealRun]
    rw [hS h.length le_rfl (by omega)]
    apply ih
    intro i hi1 hi2; simp at hi1 hi2; exact hS i (by omega) (by omega)

theorem idealRun_length (A : Adversary w N) (S : ℕ → Trace) :
    ∀ (T : ℕ) (D : Fin N → Word w) (h : Hist w), (idealRun A S T D h).length = h.length + T := by
  intro T; induction T with
  | zero => intros; rfl
  | succ T ih => intro D h; simp only [idealRun]; rw [ih]; simp; omega

/-! ## Monotonicity of the cost predicate -/

theorem costBound_mono {M : Machine w K} {fuel : ℕ} {C C' : ℕ → ℝ} {S S' : ℕ}
    (h : CostBound N M fuel C S) (hC : ∀ T, C T ≤ C' T) (hS : S ≤ S') :
    CostBound N M fuel C' S' := by
  intro O A T hh hm
  obtain ⟨h1, h2⟩ := h O A T hh hm
  exact ⟨h1.trans (hC T), fun x hx e he => (h2 x hx e he).trans_le hS⟩

theorem statSecure_mono {M : Machine w K} {fuel : ℕ} {ε ε' : ℕ → ℝ}
    (h : StatSecure N M fuel ε) (hε : ∀ T, ε T ≤ ε' T) : StatSecure N M fuel ε' := by
  obtain ⟨Sim, hS⟩ := h
  exact ⟨Sim, fun A T => close_mono (hS A T) (hε T)⟩

end OblivRAMLib

end


-- ===== Solutions.OblivRAMLib.Det =====
section

/-! # OblivRAMLib.Det — deterministic straight-line execution of machines

`DetExec M O r m r' m' t k`: from registers `r` and memory `m`, the machine performs exactly `k`
operations, each a read, a write, a skip (`sample 1`) or an oracle query (with the fixed oracle
`O`), reaching `(r', m')` with trace `t`. Such executions compose (`trans`, `iter`) and, followed by
a halting state, determine `Machine.run` exactly (`run_eq`). -/

namespace OblivRAMLib

open OblivRAM

variable {w K : ℕ}

inductive DetExec (M : Machine w K) (O : Oracle w) :
    Regs w K → Mem w → Regs w K → Mem w → Trace → ℕ → Prop
  | refl (r : Regs w K) (m : Mem w) : DetExec M O r m r m [] 0
  | read {r : Regs w K} {m : Mem w} {a : ℕ} {nx : Word w → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .read a nx → DetExec M O (nx (m a)) m r' m' t k →
        DetExec M O r m r' m' ((false, a) :: t) (k + 1)
  | write {r : Regs w K} {m : Mem w} {a : ℕ} {v : Word w} {nx : Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .write a v nx → DetExec M O nx (Function.update m a v) r' m' t k →
        DetExec M O r m r' m' ((true, a) :: t) (k + 1)
  | skip {r : Regs w K} {m : Mem w} {hk : 0 < 1} {nx : Fin 1 → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .sample 1 hk nx → DetExec M O (nx 0) m r' m' t k → DetExec M O r m r' m' t (k + 1)
  | query {r : Regs w K} {m : Mem w} {x : Fin 3 → Word w} {nx : Word w → Regs w K}
      {r' : Regs w K} {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .query x nx → DetExec M O (nx (O x)) m r' m' t k → DetExec M O r m r' m' t (k + 1)

namespace DetExec

variable {M : Machine w K} {O : Oracle w}

theorem cast {r m r' m' t k t' k'} (h : DetExec M O r m r' m' t k) (ht : t = t') (hk : k = k') :
    DetExec M O r m r' m' t' k' := ht ▸ hk ▸ h

theorem trans {r m r1 m1 t1 k1 r2 m2 t2 k2}
    (h1 : DetExec M O r m r1 m1 t1 k1) (h2 : DetExec M O r1 m1 r2 m2 t2 k2) :
    DetExec M O r m r2 m2 (t1 ++ t2) (k1 + k2) := by
  induction h1 with
  | refl => simpa using h2
  | read hs _ ih => exact (DetExec.read hs (ih h2)).cast (by simp) (by omega)
  | write hs _ ih => exact (DetExec.write hs (ih h2)).cast (by simp) (by omega)
  | skip hs _ ih => exact (DetExec.skip hs (ih h2)).cast (by simp) (by omega)
  | query hs _ ih => exact (DetExec.query hs (ih h2)).cast (by simp) (by omega)

/-- A deterministic execution followed by a halting state fixes the run, for any larger fuel. -/
theorem run_eq {r m r' m' t k} (h : DetExec M O r m r' m' t k) (hh : M.step r' = .halt) :
    ∀ f, k < f → M.run O f r m = PMF.pure (some (r', m', t)) := by
  induction h with
  | refl r m =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact Machine.run_succ_halt M O g _ _ hh
  | read hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_read M O g _ _ hs, ih hh g (by omega), PMF.pure_map]; rfl
  | write hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_write M O g _ _ hs, ih hh g (by omega), PMF.pure_map]; rfl
  | skip hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_skip M O g _ _ hs, ih hh g (by omega)]
  | query hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_query M O g _ _ hs, ih hh g (by omega)]

/-- Iterating a loop body `n` times, each iteration `c` operations with trace `τ j`. -/
theorem iter (s : ℕ → Regs w K) (mm : ℕ → Mem w) (τ : ℕ → Trace) (c : ℕ) :
    ∀ n, (∀ j < n, DetExec M O (s j) (mm j) (s (j + 1)) (mm (j + 1)) (τ j) c) →
      DetExec M O (s 0) (mm 0) (s n) (mm n) ((List.range n).flatMap τ) (n * c) := by
  intro n
  induction n with
  | zero => intro _; simpa using DetExec.refl (M := M) (O := O) (s 0) (mm 0)
  | succ n ih =>
    intro h
    have := (ih fun j hj => h j (by omega)).trans (h n (by omega))
    refine this.cast ?_ ?_
    · simp [List.range_succ, List.flatMap_append]
    · ring

/-- The trace of a deterministic execution has at most `k` events. -/
theorem length_le {r m r' m' t k} (h : DetExec M O r m r' m' t k) : t.length ≤ k := by
  induction h with
  | refl => simp
  | read _ _ ih => simp; omega
  | write _ _ ih => simp; omega
  | skip _ _ ih => omega
  | query _ _ ih => omega

end DetExec

end OblivRAMLib

end


-- ===== Solutions.PerfORAM.DetRun =====
section

/-! # PerfORAM.DetRun — a deterministic prefix of a run -/

namespace PerfORAM

open OblivRAM OblivRAMLib

variable {w K : ℕ}

/-- Prepend a trace to the outcome of a run. -/
def prependOut (t : Trace) : Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, x.2.1, t ++ x.2.2)

theorem prependOut_nil : (prependOut (w := w) (K := K) []) = id := by
  funext x; cases x <;> simp [prependOut]

theorem prependOut_append (t1 t2 : Trace) :
    (prependOut (w := w) (K := K) t1) ∘ prependOut t2 = prependOut (t1 ++ t2) := by
  funext x; cases x <;> simp [prependOut]

theorem _root_.OblivRAMLib.DetExec.run_prefix {M : Machine w K} {O : Oracle w} {r m r' m' t k}
    (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (k + f) r m = (M.run O f r' m').map (prependOut t) := by
  induction h with
  | refl r m => intro f; simp [prependOut_nil, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]

end PerfORAM

end


-- ===== Solutions.PerfORAM.Prog =====
section

set_option autoImplicit false

/-! # PerfORAM.Prog — register-addressed straight-line programs

An instruction reads or writes one cell whose address (and written value) is any function of the
registers; the next register file is any function of the registers (and the value read).
`exec` is the pure semantics; `Runs M P r` says the machine performs `P` from `r`; then the
machine's execution is the `DetExec` given by `exec` (`runs_det`). `wrapP` adds a program counter
and a reserved register set that the instructions never see (`exec_wrap`). -/

namespace PerfORAM.Prog

open OblivRAM OblivRAMLib

variable {w K : ℕ}

inductive Ins (w K : ℕ) where
  | rd (a : Regs w K → ℕ) (u : Regs w K → Word w → Regs w K)
  | wr (a : Regs w K → ℕ) (v : Regs w K → Word w) (u : Regs w K → Regs w K)

/-- Pure semantics: final registers, memory, trace. -/
def exec : List (Ins w K) → Regs w K → Mem w → Regs w K × Mem w × Trace
  | [], r, m => (r, m, [])
  | .rd a u :: p, r, m =>
    let x := exec p (u r (m (a r))) m
    (x.1, x.2.1, (false, a r) :: x.2.2)
  | .wr a v u :: p, r, m =>
    let x := exec p (u r) (Function.update m (a r) (v r))
    (x.1, x.2.1, (true, a r) :: x.2.2)

theorem exec_nil (r : Regs w K) (m : Mem w) : exec [] r m = (r, m, []) := rfl

theorem exec_append (p q : List (Ins w K)) (r : Regs w K) (m : Mem w) :
    exec (p ++ q) r m =
      ((exec q (exec p r m).1 (exec p r m).2.1).1, (exec q (exec p r m).1 (exec p r m).2.1).2.1,
        (exec p r m).2.2 ++ (exec q (exec p r m).1 (exec p r m).2.1).2.2) := by
  induction p generalizing r m with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | rd a u => simp only [List.cons_append, exec, ih, List.cons_append]
    | wr a v u => simp only [List.cons_append, exec, ih, List.cons_append]

theorem exec_trace_length (p : List (Ins w K)) (r : Regs w K) (m : Mem w) :
    (exec p r m).2.2.length = p.length := by
  induction p generalizing r m with
  | nil => rfl
  | cons i p ih => cases i <;> simp [exec, ih]

/-- The machine performs program `p` from registers `r`. -/
def Runs (M : Machine w K) : List (Ins w K) → Regs w K → Prop
  | [], _ => True
  | .rd a u :: p, r => M.step r = .read (a r) (u r) ∧ ∀ v, Runs M p (u r v)
  | .wr a v u :: p, r => M.step r = .write (a r) (v r) (u r) ∧ Runs M p (u r)

theorem runs_det (M : Machine w K) (O : Oracle w) :
    ∀ (p : List (Ins w K)) (r : Regs w K) (m : Mem w), Runs M p r →
      DetExec M O r m (exec p r m).1 (exec p r m).2.1 (exec p r m).2.2 p.length := by
  intro p
  induction p with
  | nil => intro r m _; exact DetExec.refl r m
  | cons i p ih =>
    intro r m h
    cases i with
    | rd a u => exact DetExec.read h.1 (ih _ _ (h.2 _))
    | wr a v u => exact DetExec.write h.1 (ih _ _ h.2)

/-! ### Program counter and reserved registers -/

section wrap
variable (Res : Fin (K + 3) → Prop) [DecidablePred Res] (pcR : Fin (K + 3)) [Fact (Res pcR)]

/-- Reserved registers cleared. -/
def strip (r : Regs w K) : Regs w K := fun i => if Res i then Word.zero w else r i

/-- Registers `x` with the reserved part taken from `r` and the counter set to `c`. -/
def withRes (x r : Regs w K) (c : ℕ) : Regs w K := fun i =>
  if i = pcR then Word.ofNat w c else if Res i then r i else x i

def pcOf (r : Regs w K) : ℕ := (r pcR).val

def wrapI : Ins w K → Ins w K
  | .rd a u => .rd (fun r => a (strip Res r)) (fun r v => withRes Res pcR (u (strip Res r) v) r (pcOf pcR r + 1))
  | .wr a v u => .wr (fun r => a (strip Res r)) (fun r => v (strip Res r))
      (fun r => withRes Res pcR (u (strip Res r)) r (pcOf pcR r + 1))

def wrapP (p : List (Ins w K)) : List (Ins w K) := p.map (wrapI Res pcR)

theorem strip_withRes (x r : Regs w K) (c : ℕ) : strip Res (withRes Res pcR x r c) = strip Res x := by
  funext i; unfold strip withRes
  by_cases h : Res i
  · simp [h]
  · have : i ≠ pcR := fun e => h (e ▸ (Fact.out : Res pcR))
    simp [h, this]

omit [Fact (Res pcR)] in
theorem withRes_withRes (x y r : Regs w K) (c d : ℕ) :
    withRes Res pcR x (withRes Res pcR y r c) d = withRes Res pcR x r d := by
  funext i; unfold withRes
  by_cases h1 : i = pcR
  · simp [h1]
  · by_cases h2 : Res i <;> simp [h1, h2]

omit [Fact (Res pcR)] in
theorem pcOf_withRes (x r : Regs w K) (c : ℕ) (hc : c < 2 ^ w) : pcOf pcR (withRes Res pcR x r c) = c := by
  unfold pcOf withRes; simp only [if_pos]; exact Nat.mod_eq_of_lt hc

theorem withRes_self (r : Regs w K) : withRes Res pcR (strip Res r) r (pcOf pcR r) = r := by
  funext i; unfold withRes strip pcOf
  by_cases h1 : i = pcR
  · subst h1; simp only [if_pos rfl]; exact Fin.ext (Nat.mod_eq_of_lt (r i).isLt)
  · by_cases h2 : Res i <;> simp [h1, h2]

theorem strip_strip (r : Regs w K) : strip Res (strip Res r) = strip Res r := by
  funext i; unfold strip; by_cases h : Res i <;> simp [h]

/-- The raw instruction run on stripped registers. -/
def sI : Ins w K → Ins w K
  | .rd a u => .rd (fun r => a (strip Res r)) (fun r v => strip Res (u (strip Res r) v))
  | .wr a v u => .wr (fun r => a (strip Res r)) (fun r => v (strip Res r)) (fun r => strip Res (u (strip Res r)))

def sP (p : List (Ins w K)) : List (Ins w K) := p.map (sI Res)

omit [Fact (Res pcR)] in
theorem withRes_strip (x r : Regs w K) (c : ℕ) : withRes Res pcR (strip Res x) r c = withRes Res pcR x r c := by
  funext i; unfold withRes strip
  by_cases h1 : i = pcR
  · simp [h1]
  · by_cases h2 : Res i <;> simp [h1, h2]

/-- A wrapped program runs the stripped program on the stripped registers. -/
theorem exec_wrap (p : List (Ins w K)) :
    ∀ (r : Regs w K) (m : Mem w), pcOf pcR r + p.length < 2 ^ w →
      exec (wrapP Res pcR p) r m =
        (withRes Res pcR (exec (sP Res p) (strip Res r) m).1 r (pcOf pcR r + p.length),
          (exec (sP Res p) (strip Res r) m).2.1, (exec (sP Res p) (strip Res r) m).2.2) := by
  induction p with
  | nil =>
    intro r m _
    simp only [wrapP, sP, List.map_nil, exec, List.length_nil, add_zero, withRes_strip]
    rw [← withRes_strip, withRes_self]
  | cons i p ih =>
    intro r m hlt
    simp only [List.length_cons] at hlt
    cases i with
    | rd a u =>
      simp only [wrapP, sP, List.map_cons, wrapI, sI, exec, strip_strip]
      have e := ih (withRes Res pcR (u (strip Res r) (m (a (strip Res r)))) r (pcOf pcR r + 1)) m
        (by rw [pcOf_withRes _ _ _ _ _ (by omega)]; omega)
      simp only [wrapP, sP] at e
      rw [e, strip_withRes, withRes_withRes, pcOf_withRes _ _ _ _ _ (by omega)]
      simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    | wr a v u =>
      simp only [wrapP, sP, List.map_cons, wrapI, sI, exec, strip_strip]
      have e := ih (withRes Res pcR (u (strip Res r)) r (pcOf pcR r + 1))
        (Function.update m (a (strip Res r)) (v (strip Res r)))
        (by rw [pcOf_withRes _ _ _ _ _ (by omega)]; omega)
      simp only [wrapP, sP] at e
      rw [e, strip_withRes, withRes_withRes, pcOf_withRes _ _ _ _ _ (by omega)]
      simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- The operation a wrapped instruction performs. -/
def opOf : Ins w K → Regs w K → Op w K
  | .rd a u, r => .read (a r) (u r)
  | .wr a v u, r => .write (a r) (v r) (u r)

/-- A machine that, at counter `i < |p|` and with reserved part `ρ`, performs the `i`-th wrapped
instruction of `p`, runs the wrapped program. -/
theorem runs_wrap (M : Machine w K) (p : List (Ins w K)) (G : Regs w K → Prop)
    (hG : ∀ x r c, G r → G (withRes Res pcR x r c))
    (hM : ∀ r, G r → ∀ (h : pcOf pcR r < p.length), M.step r = opOf (wrapI Res pcR (p[pcOf pcR r]'h)) r) :
    ∀ n (r : Regs w K), pcOf pcR r + n = p.length → p.length < 2 ^ w → G r →
      Runs M ((wrapP Res pcR p).drop (pcOf pcR r)) r := by
  intro n
  induction n with
  | zero =>
    intro r hn _ _
    have : (wrapP Res pcR p).drop (pcOf pcR r) = [] := by simp [wrapP, ← hn]
    rw [this]; trivial
  | succ n ih =>
    intro r hn hlt hGr
    have hi : pcOf pcR r < p.length := by omega
    have hd : (wrapP Res pcR p).drop (pcOf pcR r) =
        wrapI Res pcR (p[pcOf pcR r]'hi) :: (wrapP Res pcR p).drop (pcOf pcR r + 1) := by
      unfold wrapP
      rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_map]
    rw [hd]
    have hs := hM r hGr hi
    generalize p[pcOf pcR r]'hi = ins at hs
    cases ins with
    | rd a u =>
      refine ⟨hs, fun v => ?_⟩
      have := ih (withRes Res pcR (u (strip Res r) v) r (pcOf pcR r + 1))
        (by rw [pcOf_withRes _ _ _ _ _ (by omega)]; omega) hlt (hG _ _ _ hGr)
      rwa [pcOf_withRes _ _ _ _ _ (by omega)] at this
    | wr a v u =>
      refine ⟨hs, ?_⟩
      have := ih (withRes Res pcR (u (strip Res r)) r (pcOf pcR r + 1))
        (by rw [pcOf_withRes _ _ _ _ _ (by omega)]; omega) hlt (hG _ _ _ hGr)
      rwa [pcOf_withRes _ _ _ _ _ (by omega)] at this

end wrap

end PerfORAM.Prog

end


-- ===== Solutions.OblivRAMLib.Adaptive =====
section

/-! # OblivRAMLib.Adaptive — lazy sampling for adaptive distinct queries to a random function

A process queries a uniformly random function `O : D → X` adaptively; at each step it either
queries a point `q h = some d` (never queried before) or draws a fresh uniform value
(`q h = none`). The resulting history has the same law as when every step draws a fresh
uniform value (`adaptive_lazy`). Plus PMF algebra for uniform distributions.
-/

namespace OblivRAMLib

theorem uniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp

theorem uniform_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (Prod.mk a) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply]
    simp [Ne.symm ha]
  · simp

theorem bind_const_eq {α β : Type*} (μ : PMF α) (G : α → PMF β) (g : PMF β)
    (h : ∀ a, G a = g) : μ.bind G = g := by
  have : G = fun _ => g := funext h
  rw [this, PMF.bind_const]

/-- Splitting a uniform function at one point. -/
theorem uniform_fun_split {D X β : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
    (d : D) (F : (D → X) → PMF β) :
    (PMF.uniformOfFintype (D → X)).bind F =
      (PMF.uniformOfFintype X).bind fun x =>
        (PMF.uniformOfFintype (D → X)).bind fun O => F (Function.update O d x) := by
  classical
  let φ : X × (D → X) ≃ (D → X) × X :=
    { toFun := fun p => (Function.update p.2 d p.1, p.2 d)
      invFun := fun p => (p.1 d, Function.update p.1 d p.2)
      left_inv := by rintro ⟨x, O⟩; simp
      right_inv := by rintro ⟨O, y⟩; simp }
  have h1 : (PMF.uniformOfFintype X).bind (fun x =>
        (PMF.uniformOfFintype (D → X)).bind fun O => F (Function.update O d x)) =
      (PMF.uniformOfFintype (X × (D → X))).bind fun p => F (φ p).1 := by
    rw [uniform_prod, PMF.bind_bind]
    congr 1; funext x
    rw [PMF.bind_map]; rfl
  have h2 : (PMF.uniformOfFintype (X × (D → X))).bind (fun p => F (φ p).1) =
      (PMF.uniformOfFintype ((D → X) × X)).bind fun p => F p.1 := by
    rw [← uniform_map_equiv φ, PMF.bind_map]; rfl
  rw [h1, h2, uniform_prod, PMF.bind_bind]
  congr 1; funext O
  rw [PMF.bind_map]
  exact (bind_const_eq _ _ _ fun _ => rfl).symm

variable {D X Hst : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]

/-- Real process: query `O` at `q h`, or sample when `q h = none`. -/
noncomputable def realP (q : Hst → Option D) (nx : Hst → X → Hst) (O : D → X) :
    ℕ → Hst → PMF Hst
  | 0, h => PMF.pure h
  | T + 1, h => match q h with
    | some d => realP q nx O T (nx h (O d))
    | none => (PMF.uniformOfFintype X).bind fun x => realP q nx O T (nx h x)

/-- Ideal process: always a fresh uniform value. -/
noncomputable def idealP (nx : Hst → X → Hst) : ℕ → Hst → PMF Hst
  | 0, h => PMF.pure h
  | T + 1, h => (PMF.uniformOfFintype X).bind fun x => idealP nx T (nx h x)

theorem realP_update (q : Hst → Option D) (nx : Hst → X → Hst) (past : Hst → Set D)
    (hfresh : ∀ h d, q h = some d → d ∉ past h) (hpast : ∀ h x, past h ⊆ past (nx h x))
    (O : D → X) (d : D) (x : X) :
    ∀ T h, d ∈ past h → realP q nx (Function.update O d x) T h = realP q nx O T h := by
  intro T
  induction T with
  | zero => intro h _; rfl
  | succ T ih =>
    intro h hd
    simp only [realP]
    cases hq : q h with
    | none =>
      simp only
      congr 1; funext y; exact ih _ (hpast h y hd)
    | some d' =>
      simp only
      have hne : d' ≠ d := fun he => hfresh h d' hq (he ▸ hd)
      rw [Function.update_of_ne hne]
      exact ih _ (hpast h _ hd)

/-- **Lazy sampling.** Adaptive distinct queries to a uniformly random function look like
fresh uniform samples. -/
theorem adaptive_lazy (q : Hst → Option D) (nx : Hst → X → Hst) (past : Hst → Set D)
    (hfresh : ∀ h d, q h = some d → d ∉ past h) (hpast : ∀ h x, past h ⊆ past (nx h x))
    (hq : ∀ h d, q h = some d → ∀ x, d ∈ past (nx h x)) :
    ∀ T h, (PMF.uniformOfFintype (D → X)).bind (fun O => realP q nx O T h) = idealP nx T h := by
  intro T
  induction T with
  | zero => intro h; simp [realP, idealP]
  | succ T ih =>
    intro h
    cases hqh : q h with
    | none =>
      simp only [realP, idealP, hqh]
      rw [PMF.bind_comm]
      congr 1; funext x; exact ih _
    | some d =>
      simp only [realP, idealP, hqh]
      rw [uniform_fun_split d]
      congr 1; funext x
      simp only [Function.update_self]
      rw [← ih (nx h x)]
      congr 1; funext O
      exact realP_update q nx past hfresh hpast O d x T _ (hq h d hqh x)

end OblivRAMLib

end


-- ===== Solutions.PerfORAM.EmbedR =====
section

/-! # PerfORAM.EmbedR — randomized circuits as machine phases

`embedStep c r` executes gate `idx r` of `c`: `k` reads into registers `3..3+k-1`, one `sample m`
(the gate's draw, kept in register `1020`), `k` writes, one skip that advances the two-word gate
counter and clears the scratch registers. A machine whose step agrees with `embedStep c` while the
counter is inside `c` runs the circuit with a uniformly random tape (`circuit_run`). Registers
`0,1,2` and `515..1019` are untouched (`KeptR`). Gate arity `≤ 512`. -/

namespace PerfORAM.EmbedR

open OblivRAM OblivRAMLib

variable {w : ℕ}

abbrev Circ (w : ℕ) := OblivCircuit.Circuit (Word w)
abbrev G (w : ℕ) := OblivCircuit.Gate (Word w)
abbrev Rg (w : ℕ) := Regs w 1021

def iR : Fin (1021 + 3) := 1020
def iGh : Fin (1021 + 3) := 1021
def iJ : Fin (1021 + 3) := 1022
def iG : Fin (1021 + 3) := 1023

def idx (r : Rg w) : ℕ := (r iGh).val * 2 ^ w + (r iG).val
def vReg (j : ℕ) : Fin (1021 + 3) := ⟨(3 + j) % 1024, Nat.mod_lt _ (by norm_num)⟩
def vals (r : Rg w) (k : ℕ) : Fin k → Word w := fun i => r (vReg i)
def gateAt (c : Circ w) (i : ℕ) : Option (G w) := (c.drop i).head?

/-- Scratch registers: `3..514`, `1020`, `1022`. -/
def Scratch (i : Fin (1021 + 3)) : Prop := (3 ≤ i.val ∧ i.val < 515) ∨ i = iR ∨ i = iJ
instance : DecidablePred (Scratch) := fun i => by unfold Scratch; infer_instance

/-- Registers the embedding never changes. -/
def KeptR (i : Fin (1021 + 3)) : Prop := ¬ Scratch i ∧ i ≠ iG ∧ i ≠ iGh

/-- Set the gate counter to `n`. -/
def setIdx (r : Rg w) (n : ℕ) : Rg w :=
  Function.update (Function.update r iG (Word.ofNat w (n % 2 ^ w))) iGh (Word.ofNat w (n / 2 ^ w))

/-- Advance: counter `+1`, scratch registers cleared. -/
def advance (r : Rg w) : Rg w := fun i =>
  if Scratch i then Word.zero w else setIdx r (idx r + 1) i

instance (g : G w) : NeZero g.m := ⟨g.m_pos.ne'⟩

def rhoOf (g : G w) (r : Rg w) : Fin g.m :=
  if h : (r iR).val < g.m then ⟨_, h⟩ else ⟨0, g.m_pos⟩

def embedStep (c : Circ w) (r : Rg w) : Op w 1021 :=
  match gateAt c (idx r) with
  | none => .halt
  | some g =>
    if hj : (r iJ).val < g.k then
      .read (g.addr ⟨(r iJ).val, hj⟩)
        (fun v => Function.update (Function.update r (vReg (r iJ).val) v) iJ
          (Word.ofNat w ((r iJ).val + 1)))
    else if hk : (r iJ).val = g.k then
      .sample g.m g.m_pos (fun ρ => Function.update (Function.update r iR (Word.ofNat w ρ.val)) iJ
          (Word.ofNat w (g.k + 1)))
    else if hj2 : (r iJ).val < 2 * g.k + 1 then
      .write (g.addr ⟨(r iJ).val - g.k - 1, by omega⟩)
        (g.f (vals r g.k) (rhoOf g r) ⟨(r iJ).val - g.k - 1, by omega⟩)
        (Function.update r iJ (Word.ofNat w ((r iJ).val + 1)))
    else .sample 1 Nat.one_pos (fun _ => advance r)

def embedR (c : Circ w) : Machine w 1021 := ⟨embedStep c⟩

def addrN (g : G w) (i : ℕ) : ℕ := if h : i < g.k then g.addr ⟨i, h⟩ else 0

def gateTrace (g : G w) : Trace :=
  (List.range g.k).map (fun i => (false, addrN g i)) ++ (List.range g.k).map (fun i => (true, addrN g i))

def circTrace (c : Circ w) : Trace := c.flatMap gateTrace

theorem circTrace_length (c : Circ w) : (circTrace c).length = 2 * OblivCircuit.Circuit.cost c := by
  induction c with
  | nil => simp [circTrace, OblivCircuit.Circuit.cost]
  | cons g c ih =>
    simp only [circTrace, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]; simp [gateTrace, OblivCircuit.Circuit.cost]; ring

theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h

theorem vReg_val {j : ℕ} (hj : j < 1021) : (vReg j).val = 3 + j := by
  simp [vReg, Nat.mod_eq_of_lt (show 3 + j < 1024 by omega)]

theorem vReg_scratch {j : ℕ} (hj : j < 512) : Scratch (vReg j) := by
  left; rw [vReg_val (by omega)]; omega

theorem vReg_ne_J {j : ℕ} (hj : j < 512) : vReg j ≠ iJ := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iJ] at this; omega
theorem vReg_ne_R {j : ℕ} (hj : j < 512) : vReg j ≠ iR := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iR] at this; omega
theorem vReg_ne_G {j : ℕ} (hj : j < 512) : vReg j ≠ iG := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iG] at this; omega
theorem vReg_ne_Gh {j : ℕ} (hj : j < 512) : vReg j ≠ iGh := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iGh] at this; omega
theorem vReg_inj {i j : ℕ} (hi : i < 512) (hj : j < 512) (h : vReg i = vReg j) : i = j := by
  have := congrArg Fin.val h; rw [vReg_val (by omega), vReg_val (by omega)] at this; omega

theorem kept_ne_scratch {i j : Fin (1021 + 3)} (hi : KeptR i) (hj : Scratch j) : i ≠ j := by
  rintro rfl; exact hi.1 hj

theorem idx_upd (r : Rg w) (i : Fin (1021 + 3)) (v : Word w) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    idx (Function.update r i v) = idx r := by
  unfold idx; rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]

theorem scratch_ne_G {i : Fin (1021 + 3)} (h : Scratch i) : i ≠ iG := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iG] at h
  · decide
  · decide
theorem scratch_ne_Gh {i : Fin (1021 + 3)} (h : Scratch i) : i ≠ iGh := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iGh] at h
  · decide
  · decide

theorem idx_setIdx (r : Rg w) (n : ℕ) (hn : n < 2 ^ w * 2 ^ w) : idx (setIdx r n) = n := by
  unfold idx setIdx
  rw [Function.update_self, Function.update_of_ne (by decide : iG ≠ iGh), Function.update_self]
  rw [ofNat_val (Nat.mod_lt _ (Nat.two_pow_pos w)), ofNat_val (Nat.div_lt_of_lt_mul hn)]
  exact Nat.div_add_mod' n (2 ^ w)

theorem setIdx_idx (r : Rg w) : setIdx r (idx r) = r := by
  have hlt : (r iG).val < 2 ^ w := (r iG).isLt
  have h1 : idx r % 2 ^ w = (r iG).val := by unfold idx; rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hlt
  have h2 : idx r / 2 ^ w = (r iGh).val := by
    unfold idx; rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt, add_zero]
  funext i
  unfold setIdx
  by_cases hi : i = iGh
  · subst hi; rw [Function.update_self, h2]; exact Fin.ext (ofNat_val (r iGh).isLt)
  · rw [Function.update_of_ne hi]
    by_cases hi' : i = iG
    · subst hi'; rw [Function.update_self, h1]; exact Fin.ext (ofNat_val hlt)
    · rw [Function.update_of_ne hi']

theorem setIdx_setIdx (r : Rg w) (a b : ℕ) : setIdx (setIdx r a) b = setIdx r b := by
  funext i; unfold setIdx
  by_cases hi : i = iGh
  · subst hi; simp
  · by_cases hi' : i = iG
    · subst hi'; simp [Function.update_of_ne (by decide : iG ≠ iGh)]
    · simp [Function.update_of_ne hi, Function.update_of_ne hi']

theorem setIdx_kept (r : Rg w) (n : ℕ) (i : Fin (1021 + 3)) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    setIdx r n i = r i := by
  unfold setIdx; rw [Function.update_of_ne h2, Function.update_of_ne h1]

/-- The cleared state: scratch registers zero. -/
def Clean (r : Rg w) : Prop := ∀ i, Scratch i → r i = Word.zero w

/-- Memory after the first `j` writes of gate `g` with draw `ρ`. -/
noncomputable def memW (g : G w) (mem : Mem w) (ρ : Fin g.m) : ℕ → Mem w
  | 0 => mem
  | j + 1 => if h : j < g.k then
      Function.update (memW g mem ρ j) (g.addr ⟨j, h⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, h⟩)
    else memW g mem ρ j

theorem memW_apply (g : G w) (mem : Mem w) (ρ : Fin g.m) :
    ∀ j ≤ g.k, ∀ a, memW g mem ρ j a =
      if h : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a then
        g.f (fun i => mem (g.addr i)) ρ (Classical.choose h) else mem a := by
  intro j
  induction j with
  | zero => intro _ a; simp [memW]
  | succ j ih =>
    intro hj a
    simp only [memW, dif_pos (show j < g.k by omega)]
    by_cases ha : g.addr ⟨j, by omega⟩ = a
    · subst ha
      rw [Function.update_self]
      have hex : ∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = g.addr ⟨j, by omega⟩ :=
        ⟨⟨j, by omega⟩, by simp, rfl⟩
      rw [dif_pos hex]
      have := (Classical.choose_spec hex).2
      rw [g.addr_inj this]
    · rw [Function.update_of_ne (Ne.symm ha), ih (by omega) a]
      have hiff : (∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a) ↔
          (∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = a) := by
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          refine ⟨i, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply ha; rw [← h]; congr 1; exact Fin.ext hi.symm
      by_cases hex : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a
      · rw [dif_pos hex, dif_pos (hiff.mp hex)]
        congr 1
        exact g.addr_inj ((Classical.choose_spec hex).2.trans (Classical.choose_spec (hiff.mp hex)).2.symm)
      · rw [dif_neg hex, dif_neg (fun h => hex (hiff.mpr h))]

theorem memW_full (g : G w) (mem : Mem w) (ρ : Fin g.m) : memW g mem ρ g.k = g.apply mem ρ := by
  funext a
  rw [memW_apply g mem ρ g.k le_rfl a]
  unfold OblivCircuit.Gate.apply
  have hiff : (∃ i : Fin g.k, (i : ℕ) < g.k ∧ g.addr i = a) ↔ (∃ i, g.addr i = a) :=
    ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  by_cases hex : ∃ i, g.addr i = a
  · rw [dif_pos (hiff.mpr hex), dif_pos hex]
    congr 1
    exact g.addr_inj ((Classical.choose_spec (hiff.mpr hex)).2.trans (Classical.choose_spec hex).symm)
  · rw [dif_neg (fun h => hex (hiff.mp h)), dif_neg hex]

section run

variable (c : Circ w) (M : Machine w 1021) (O : Oracle w) (Q : Rg w → Prop)
  (hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r)

include hQ hM in
/-- One gate: `k` reads, the draw, `k` writes, the advance. -/
theorem gate_run (g : G w) (gi : ℕ) (hg : gateAt c gi = some g) (hk : g.k ≤ 512)
    (hm : g.m ≤ 2 ^ w) (h2k : 2 * g.k + 2 < 2 ^ w) (_hgi : gi + 1 < 2 ^ w * 2 ^ w)
    (r : Rg w) (mem : Mem w) (hQr : Q r) (hC : Clean r) (hG : idx r = gi) :
    ∀ f, M.run O (2 * g.k + 2 + f) r mem =
      (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
        (M.run O f (setIdx r (gi + 1)) (g.apply mem ρ)).map (prependOut (gateTrace g)) := by
  have hJGh : iJ ≠ iGh := by decide
  have hJG : iJ ≠ iG := by decide
  have hRG : iR ≠ iG := by decide
  have hRGh : iR ≠ iGh := by decide
  have hRJ : iR ≠ iJ := by decide
  have hgn : gateAt c gi ≠ none := by rw [hg]; simp
  have hJ0 : (r iJ).val = 0 := by rw [hC iJ (Or.inr (Or.inr rfl))]; rfl
  -- reads
  have hread : ∀ j ≤ g.k, ∃ rj, DetExec M O r mem rj mem
      ((List.range j).map (fun i => (false, addrN g i))) j ∧ idx rj = gi ∧ (rj iJ).val = j ∧
      (∀ i < j, rj (vReg i) = mem (addrN g i)) ∧ (∀ i, i ≠ iJ → (∀ i' < j, i ≠ vReg i') → rj i = r i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨r, by simpa using DetExec.refl _ _, hG, hJ0, fun i hi => by omega,
        fun _ _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV, hKp⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => hKp i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
      have hs : M.step rj = .read (g.addr ⟨j, by omega⟩)
          (fun v => Function.update (Function.update rj (vReg j) v) iJ (Word.ofNat w (j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hj' : (rj iJ).val < g.k := by omega
        simp only [embedStep, hG', hg, dif_pos hj']
        simp only [hJ']
      refine ⟨_, (hex.trans (DetExec.read hs (DetExec.refl _ _))).cast ?_ rfl, ?_, ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ (vReg_ne_G (by omega)) (vReg_ne_Gh (by omega)), hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi
        rw [Function.update_of_ne (vReg_ne_J (by omega))]
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; simp [addrN, show i < g.k by omega]
        · rw [Function.update_of_ne, hV i (by omega)]
          intro h; exact hij (vReg_inj (by omega) (by omega) h)
      · intro i hi1 hi2
        rw [Function.update_of_ne hi1, Function.update_of_ne (hi2 j (by omega)),
          hKp i hi1 (fun i' hi' => hi2 i' (by omega))]
  obtain ⟨rk, hexk, hGk, hJk, hVk, hKk⟩ := hread g.k le_rfl
  have hQk : Q rk := hQ r rk (fun i hi => hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
    (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
  -- the draw
  have hsamp : M.step rk = .sample g.m g.m_pos (fun ρ => Function.update (Function.update rk iR
      (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))) := by
    rw [hM rk hQk (by rw [hGk]; exact hgn)]
    simp only [embedStep, hGk, hg, dif_neg (show ¬ (rk iJ).val < g.k by omega), dif_pos hJk]
  intro f
  rw [show 2 * g.k + 2 + f = g.k + ((g.k + 1 + f) + 1) by omega, hexk.run_prefix,
    Machine.run_succ_sample M O _ _ _ hsamp, PMF.map_bind]
  congr 1; funext ρ
  -- writes
  set r0 := Function.update (Function.update rk iR (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))
    with hr0
  have hrho : rhoOf g r0 = ρ := by
    unfold rhoOf
    have : (r0 iR).val = ρ.val := by
      rw [hr0, Function.update_of_ne hRJ, Function.update_self]; exact ofNat_val (lt_of_lt_of_le ρ.isLt hm)
    rw [dif_pos (by rw [this]; exact ρ.isLt)]; exact Fin.ext this
  have hwrite : ∀ j ≤ g.k, ∃ r', DetExec M O r0 mem r' (memW g mem ρ j)
      ((List.range j).map (fun i => (true, addrN g i))) j ∧ idx r' = gi ∧
      (r' iJ).val = g.k + 1 + j ∧ ∀ i, i ≠ iJ → r' i = r0 i := by
    intro j
    induction j with
    | zero => intro _; refine ⟨r0, by simpa [memW] using DetExec.refl _ _, ?_, ?_, fun _ _ => rfl⟩
              · rw [hr0, idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ hRG hRGh, hGk]
              · rw [hr0, Function.update_self]; exact ofNat_val (by omega)
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => by
        rw [hV i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
          hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
            (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
      have hvals : vals rj g.k = fun i => mem (g.addr i) := by
        funext i; simp only [vals]
        rw [hV _ (vReg_ne_J (by omega)), hr0, Function.update_of_ne (vReg_ne_J (by omega)),
          Function.update_of_ne (vReg_ne_R (by omega)), hVk i i.isLt]; simp [addrN]
      have hrj : rhoOf g rj = ρ := by
        rw [← hrho]; unfold rhoOf; rw [hV iR hRJ]
      have hs : M.step rj = .write (g.addr ⟨j, by omega⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩)
          (Function.update rj iJ (Word.ofNat w (g.k + 1 + j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hfin : (⟨(rj iJ).val - g.k - 1, by omega⟩ : Fin g.k) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
        simp only [embedStep, hG', hg, dif_neg (show ¬ (rj iJ).val < g.k by omega),
          dif_neg (show ¬ (rj iJ).val = g.k by omega), dif_pos (show (rj iJ).val < 2 * g.k + 1 by omega)]
        rw [hfin, hvals, hrj, hJ']
      have hm' : memW g mem ρ (j + 1) = Function.update (memW g mem ρ j) (g.addr ⟨j, by omega⟩)
          (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩) := by
        simp [memW, show j < g.k by omega]
      rw [hm']
      refine ⟨_, (hex.trans (DetExec.write hs (DetExec.refl _ _))).cast ?_ (by omega), ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi; rw [Function.update_of_ne hi, hV i hi]
  obtain ⟨rw', hexw, hGw, hJw, hKw⟩ := hwrite g.k le_rfl
  have hQw : Q rw' := hQ r rw' (fun i hi => by
    rw [hKw i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
      hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
  have hskip : M.step rw' = .sample 1 Nat.one_pos (fun _ => advance rw') := by
    rw [hM rw' hQw (by rw [hGw]; exact hgn)]
    simp only [embedStep, hGw, hg, dif_neg (show ¬ (rw' iJ).val < g.k by omega),
      dif_neg (show ¬ (rw' iJ).val = g.k by omega), dif_neg (show ¬ (rw' iJ).val < 2 * g.k + 1 by omega)]
  have hadv : advance rw' = setIdx r (gi + 1) := by
    funext i
    unfold advance
    by_cases hs : Scratch i
    · rw [if_pos hs, setIdx_kept _ _ _ (scratch_ne_G hs) (scratch_ne_Gh hs), hC i hs]
    · rw [if_neg hs, hGw]
      by_cases h1 : i = iG
      · subst h1; unfold setIdx; rw [Function.update_of_ne (by decide), Function.update_self,
          Function.update_of_ne (by decide), Function.update_self]
      · by_cases h2 : i = iGh
        · subst h2; unfold setIdx; rw [Function.update_self, Function.update_self]
        · rw [setIdx_kept _ _ _ h1 h2, setIdx_kept _ _ _ h1 h2, hKw i (fun e => hs (Or.inr (Or.inr e))),
            hr0, Function.update_of_ne (fun e => hs (Or.inr (Or.inr e))),
            Function.update_of_ne (fun e => hs (Or.inr (Or.inl e))),
            hKk i (fun e => hs (Or.inr (Or.inr e))) (fun i' hi' e => hs (e ▸ vReg_scratch (by omega)))]
  rw [show g.k + 1 + f = g.k + (f + 1) by omega, hexw.run_prefix, Machine.run_succ_skip M O _ _ _ hskip, hadv, memW_full, PMF.map_comp,
    prependOut_append]
  rfl

instance tapeNonempty : (d : Circ w) → Nonempty (OblivCircuit.Circuit.Tape d)
  | [] => ⟨PUnit.unit⟩
  | g :: d => ⟨(⟨0, g.m_pos⟩, (tapeNonempty d).some)⟩

include hQ hM in
/-- **Randomized circuit embedding.** Started at gate `0` with clean scratch registers, the machine
runs the whole circuit with a uniformly random tape, then continues from `setIdx r |c|`. -/
theorem circuit_run (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w) :
    ∀ n gi (r : Rg w) (mem : Mem w) (d : Circ w), gi + n = c.length → c.drop gi = d →
      Q r → Clean r → idx r = gi → ∀ f,
      M.run O (2 * OblivCircuit.Circuit.cost d + 2 * d.length + f) r mem =
        (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d)).bind fun t =>
          (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run d t mem)).map
            (prependOut (circTrace d)) := by
  intro n
  induction n with
  | zero =>
    intro gi r mem d hn hd hQr hC hG f
    have : d = [] := by rw [← hd]; simp; omega
    subst this
    have hr : setIdx r c.length = r := by rw [← hn, add_zero, ← hG, setIdx_idx]
    simp only [OblivCircuit.Circuit.cost, List.map_nil, List.sum_nil, List.length_nil, mul_zero,
      zero_add, hr, circTrace, List.flatMap_nil, prependOut_nil, PMF.map_id]
    exact (PMF.bind_const _ _).symm
  | succ n ih =>
    intro gi r mem d hn hd hQr hC hG f
    obtain ⟨g, d', rfl⟩ : ∃ g d', d = g :: d' := by
      cases d with
      | nil => exfalso; have := congrArg List.length hd; simp at this; omega
      | cons g d' => exact ⟨g, d', rfl⟩
    have hgmem : g ∈ c := List.mem_of_mem_drop (by rw [hd]; simp)
    have hg : gateAt c gi = some g := by simp [gateAt, hd]
    have hd' : c.drop (gi + 1) = d' := by rw [← List.drop_drop, hd]; rfl
    have hcost : 2 * OblivCircuit.Circuit.cost (g :: d') + 2 * (g :: d').length + f =
        2 * g.k + 2 + (2 * OblivCircuit.Circuit.cost d' + 2 * d'.length + f) := by
      simp [OblivCircuit.Circuit.cost]; ring
    rw [hcost, gate_run c M O Q hQ hM g gi hg (hk g hgmem) (hm g hgmem) (h2k g hgmem) (by omega)
      r mem hQr hC hG]
    have hQ' : Q (setIdx r (gi + 1)) := hQ r _ (fun i hi => setIdx_kept _ _ _ hi.2.1 hi.2.2) hQr
    have hC' : Clean (setIdx r (gi + 1)) := fun i hi => by
      rw [setIdx_kept _ _ _ (scratch_ne_G hi) (scratch_ne_Gh hi)]; exact hC i hi
    have hG' : idx (setIdx r (gi + 1)) = gi + 1 := idx_setIdx _ _ (by omega)
    simp_rw [ih (gi + 1) _ _ d' (by omega) hd' hQ' hC' hG' f, setIdx_setIdx]
    have hu : ∀ {β : Type} (F : Fin g.m × OblivCircuit.Circuit.Tape d' → PMF β),
        (PMF.uniformOfFintype (Fin g.m × OblivCircuit.Circuit.Tape d')).bind F =
          (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
            (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d')).bind fun t => F (ρ, t) := by
      intro β F
      rw [uniform_prod, PMF.bind_bind]
      congr 1; funext ρ; rw [PMF.bind_map]; rfl
    rw [eq_comm]
    refine (hu (fun t => PMF.map (prependOut (circTrace (g :: d')))
      (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run (g :: d') t mem)))).trans ?_
    congr 1; funext ρ
    rw [PMF.map_bind]
    congr 1; funext t
    rw [PMF.map_comp, prependOut_append]
    rfl

end run

end PerfORAM.EmbedR

end


-- ===== Solutions.PerfORAM.Prune =====
section

set_option autoImplicit false

/-! # PerfORAM.Prune — dropping gates of arity `0`

A gate with `k = 0` touches no cell, so removing it changes neither the law of the final memory
(`RunD_prune`) nor the trace (`circTrace_prune`) nor the cost; afterwards the length is at most
the cost (`prune_length`). -/

namespace PerfORAM

open OblivCircuit

variable {W : Type}

def prune (c : Circuit W) : Circuit W := c.filter fun g => g.k ≠ 0

theorem apply_k0 (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) (ρ : Fin g.m) : g.apply mem ρ = mem := by
  funext a
  unfold Gate.apply
  rw [dif_neg]
  rintro ⟨i, -⟩
  exact absurd i.2 (by omega)

theorem RunD_single (g : Gate W) (hg : g.k = 0) (mem : ℕ → W) : RunD [g] mem = PMF.pure mem :=
  RunD_det _ _ _ fun t => by simp [Circuit.run, apply_k0 g hg]

theorem RunD_prune : ∀ (c : Circuit W) (mem : ℕ → W), RunD (prune c) mem = RunD c mem := by
  intro c
  induction c with
  | nil => intro mem; rfl
  | cons g c ih =>
    intro mem
    by_cases hg : g.k = 0
    · have : prune (g :: c) = prune c := by simp [prune, hg]
      rw [this, ih, show g :: c = [g] ++ c from rfl, RunD_append, RunD_single g hg, PMF.pure_bind]
    · have : prune (g :: c) = [g] ++ prune c := by simp [prune, hg]
      rw [this, show g :: c = [g] ++ c from rfl, RunD_append, RunD_append]
      congr 1; funext m; exact ih m

theorem prune_cost : ∀ c : Circuit W, Circuit.cost (prune c) = Circuit.cost c := by
  intro c
  induction c with
  | nil => rfl
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost, hg] at ih ⊢; exact ih
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; exact ih

theorem prune_length : ∀ c : Circuit W, (prune c).length ≤ Circuit.cost c := by
  intro c
  induction c with
  | nil => simp [prune]
  | cons g c ih =>
    by_cases hg : g.k = 0
    · simp only [prune, List.filter_cons, hg, ne_eq, not_true_eq_false, decide_false] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega
    · simp only [prune, List.filter_cons, hg, ne_eq, not_false_eq_true, decide_true] at ih ⊢
      simp [Circuit.cost] at ih ⊢; omega

theorem mem_prune {c : Circuit W} {g : Gate W} (h : g ∈ prune c) : g ∈ c := (List.mem_filter.mp h).1

theorem circTrace_prune {w : ℕ} : ∀ c : EmbedR.Circ w, EmbedR.circTrace (prune c) = EmbedR.circTrace c := by
  intro c
  induction c with
  | nil => rfl
  | cons g c ih =>
    by_cases hg : g.k = 0
    · have : prune (g :: c) = prune c := by simp [prune, hg]
      rw [this, ih]; simp [EmbedR.circTrace, EmbedR.gateTrace, hg]
    · have : prune (g :: c) = g :: prune c := by simp [prune, hg]
      rw [this]; simp only [EmbedR.circTrace, List.flatMap_cons] at ih ⊢; rw [ih]

end PerfORAM

end


-- ===== Solutions.PerfORAM.Machine =====
section

set_option autoImplicit false

/-! # PerfORAM.Machine — U3b: the ORAM machine of design U

Registers (`Fin 1024`): `0,1,2` request (op, address, data) / answer in `0`; `515` phase
(`0` lookup program, `1` rebuild circuit); `516` counter `t`; `517` top flag; `518` program
counter; `519` init flag; `520,521` current pointer (level, slot); `522` probe slot; `523` answer;
`600..671` the fetched block `F`. EmbedR uses `3..514`, `1020..1023`.

One access: (lookup program, `prog`) root record read + root tag/id written; for each depth
`d = D−1..0` (index `jd = D−1−d`) and each full level `k` (increasing): read `DP_k[D·age k + jd]`,
probe slot `p` (= pointer slot if the pointer names level `k`, else the DP value): 72 reads (into
`F` if found), 72 writes of the consumed record; then 72 writes of `F` (data word updated at depth
`0`) into unit slot `d`, and the pointer to the next path block is taken from `F`. Then the rebuild
circuit `rbc j` (`j = jOf t`) via `embedStep`, then one skip to the canonical halted registers
(`fin`), which halt (register 1 = `2^w − 1`). -/

namespace PerfORAM.Mach

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog OblivRAMLib.CExt

variable {w : ℕ}

abbrev Rg (w : ℕ) := Regs w 1021

def phR : Fin 1024 := 515
def tR : Fin 1024 := 516
def topR : Fin 1024 := 517
def pcR : Fin 1024 := 518
def initR : Fin 1024 := 519
def rA : Fin 1024 := 520
def rS : Fin 1024 := 521
def rP : Fin 1024 := 522
def rAns : Fin 1024 := 523
def fR (i : ℕ) : Fin 1024 := ⟨600 + i % 72, by omega⟩

def Res (i : Fin 1024) : Prop := i = phR ∨ i = tR ∨ i = topR ∨ i = pcR ∨ i = initR
instance : DecidablePred Res := fun i => by unfold Res; infer_instance
instance : Fact (Res pcR) := ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

def addrOf (r : Rg w) : ℕ := (r 1).val

/-- `F` := fresh live record of block `b`. -/
def fresh (b : ℕ) (r : Rg w) : Rg w := fun i =>
  if 600 ≤ i.val ∧ i.val < 672 then (if i.val = 601 then wN w 1 else if i.val = 602 then wN w b else z w)
  else r i

/-- Current pointer := pointer field `bit` of `F`. -/
def setPtr (bit : ℕ) (r : Rg w) : Rg w :=
  Function.update (Function.update r rA (r (fR (3 + 2 * bit)))) rS (r (fR (4 + 2 * bit)))

/-- After the root (`d = D`) or the block of depth `d ≥ 1`: point to the depth-`d−1` path block. -/
def nextBlk (D d : ℕ) (r : Rg w) : Rg w :=
  fresh (pid D (addrOf r) (d - 1)) (setPtr (pid D (addrOf r) (d - 1) % 2) r)

section prog
variable (D K : ℕ)

def rootP : List (Ins w 1021) :=
  (List.range 72).map (fun i => Ins.rd (fun _ => Rt + i) (fun r v => Function.update r (fR i) v)) ++
  [Ins.wr (fun _ => Rt + 1) (fun _ => wN w 1) id,
   Ins.wr (fun _ => Rt + 2) (fun _ => wN w 1) (nextBlk D D)]

/-- Probe of level `k` with DP index `c`. -/
def probeP (k c : ℕ) : List (Ins w 1021) :=
  [Ins.rd (fun _ => dpB D K k + c) (fun r v => Function.update r rP (if (r rA).val = k then r rS else v))] ++
  (List.range 72).map (fun i => Ins.rd (fun r => lvB D k + 72 * (r rP).val + i)
    (fun r v => if (r rA).val = k then Function.update r (fR i) v else r)) ++
  (List.range 72).map (fun i => Ins.wr (fun r => lvB D k + 72 * (r rP).val + i)
    (fun _ => if i = 1 then wN w 3 else z w) id)

/-- Word `i` of the block written to unit slot `d` (data update at depth `0`). -/
def valU (d i : ℕ) (r : Rg w) : Word w :=
  if d = 0 ∧ (r 0).val = 1 ∧ i = 8 + addrOf r % 64 then r 2 else r (fR i)

def endDepth (d : ℕ) (r : Rg w) : Rg w :=
  if d = 0 then Function.update r rAns (r (fR (8 + addrOf r % 64))) else nextBlk D d r

def unitP (d : ℕ) : List (Ins w 1021) :=
  (List.range 72).map (fun i => Ins.wr (fun _ => Ub + 72 * d + i) (valU d i)
    (if i = 71 then endDepth D d else id))

/-- The lookup program for counter `t` and top flag `top`. -/
def prog (t : ℕ) (top : Bool) : List (Ins w 1021) :=
  rootP D ++ (List.range D).flatMap fun jd =>
    (FL K t top).flatMap (fun k => probeP D K k (D * age K t k + jd)) ++ unitP D (D - 1 - jd)

end prog

section machine
variable (hC : PerfORAM.CompactStmt) (D K : ℕ)

/-- Side conditions of `rb_exists` for level `j`. -/
def RbCond (j : ℕ) : Prop :=
  (RLj D K j).Ok ∧ (RLj D K j).nA ≤ (RLj D K j).nW ∧ 0 < (RLj D K j).Rt ∧
    (RLj D K j).DPj + (RLj D K j).nL ≤ Qb D K ∧ (RLj D K j).nL < 2 ^ w

open Classical in
/-- The rebuild circuit of level `j`. -/
noncomputable def rbc (j : ℕ) : EmbedR.Circ w :=
  if h : RbCond (w := w) D K j then
    prune (Classical.choose (rb_exists hC (RLj D K j) h.1 h.2.1 0 (Qb D K) h.2.2.1 h.2.2.2.1 h.2.2.2.2))
  else []

def tOf (r : Rg w) : ℕ := (r tR).val
def topOf (r : Rg w) : Bool := decide ((r topR).val = 1)

/-- Counter and top flag after the access. -/
def tNext (K t : ℕ) : ℕ := if t + 1 = 2 ^ (K - 1) then 0 else t + 1
def topNext (K t : ℕ) (top : Bool) : Bool := top || decide (t + 1 = 2 ^ (K - 1))

/-- Halted registers of a state: answer, marker, counter, top flag, init flag. -/
def encR (t : ℕ) (top init : Bool) (ans : Word w) : Rg w := fun i =>
  if i.val = 0 then ans
  else if i.val = 1 then (if init then wN w (2 ^ w - 1) else z w)
  else if i = tR then wN w t
  else if i = topR then wN w (if top then 1 else 0)
  else if i = initR then wN w (if init then 1 else 0)
  else z w

def fin (r : Rg w) : Rg w :=
  encR (tNext K (tOf r)) (topNext K (tOf r) (topOf r)) true (r rAns)

def toRb (r : Rg w) : Rg w := Function.update (Function.update r phR (z w)) phR (wN w 1)

noncomputable def step (r : Rg w) : Op w 1021 :=
  if (r 1).val = 2 ^ w - 1 then .halt
  else if (r phR).val = 0 then
    (if h : pcOf pcR r < (prog (w := w) D K (tOf r) (topOf r)).length then
      opOf (wrapI Res pcR ((prog D K (tOf r) (topOf r))[pcOf pcR r]'h)) r
     else .sample 1 Nat.one_pos fun _ => withRes Res pcR r (toRb r) 0)
  else if (r phR).val = 1 then
    (if EmbedR.idx r < (rbc (w := w) hC D K (jOf K (tOf r))).length then EmbedR.embedStep (rbc hC D K (jOf K (tOf r))) r
     else .sample 1 Nat.one_pos fun _ => fin K r)
  else .halt

noncomputable def M : Machine w 1021 := ⟨step hC D K⟩

end machine

end PerfORAM.Mach

end


-- ===== Solutions.PerfORAM.Inv2 =====
section

set_option autoImplicit false

/-! # PerfORAM.Inv2 — invariants used by the encoding

* `Unrev`: an element of a full level whose block has left the level was revealed;
* `DatI`: a nonzero data word lives in a written leaf block. -/

namespace PerfORAM.Abs

open OblivRAM

variable {w N D K : ℕ}

def Unrev (s : St w N D K) : Prop :=
  ∀ k, full s k → ∀ e (he : e < (s.ids k).length), s.loc ((s.ids k)[e]) ≠ k →
    ∃ x ∈ s.R, x.1.val = k ∧ x.2.1 = e

def DatI (s : St w N D K) : Prop :=
  ∀ a : Fin N, s.dat a ≠ Word.zero w → s.loc (leaf D a) ≠ 0

theorem unrev_s0 : Unrev (s0 w N D K) := by
  intro k _ e he; simp [s0] at he

theorem datI_s0 : DatI (s0 w N D K) := by
  intro a h; simp [s0] at h

theorem jS_pos (hK : 1 ≤ K) (s : St w N D K) : 1 ≤ jS s := by
  unfold jS jOf; split_ifs <;> omega

theorem locN_ne_zero (hK : 1 ≤ K) (s : St w N D K) (a b : ℕ) (h : s.loc b ≠ 0) : locN s a b ≠ 0 := by
  have := jS_pos hK s
  unfold locN; split_ifs <;> omega

theorem leaf_eq_pid (a : ℕ) : leaf D a = pid D a 0 := by simp [pid]

theorem datI_step (hD : 1 ≤ D) (hK : 1 ≤ K) (s : St w N D K) (hs : DatI s) (q : Req w N)
    (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) : DatI (stepR s q R1) := by
  intro a' h
  show locN s q.addr (leaf D a') ≠ 0
  by_cases hw : q.isWrite = true ∧ a' = q.addr
  · obtain ⟨_, hqa⟩ := hw
    rw [hqa]
    have : onPathB D q.addr (leaf D q.addr) = true := (onPathB_iff _ _).mpr ⟨0, hD, (leaf_eq_pid _).symm⟩
    unfold locN; rw [if_pos (Or.inl this)]; have := jS_pos hK s; omega
  · have h' : s.dat a' ≠ Word.zero w := by
      intro h0; apply h
      show (if q.isWrite then Function.update s.dat q.addr q.data else s.dat) a' = _
      split_ifs with hq
      · rw [Function.update_of_ne (fun e => hw ⟨hq, e⟩)]; exact h0
      · exact h0
    exact locN_ne_zero hK s _ _ (hs a' h')

/-- The probe of level `k` at depth `d` (`k` full, `d < D`). -/
theorem exists_probe (s : St w N D K) (k : ℕ) (hk : full s k) (hkK : k ≤ K) (d : ℕ) (hd : d < D) :
    ∃ i : Fin (r s), jd s i = D - 1 - d ∧ kN s i = k := by
  have hmem : k ∈ FL K s.t s.top := (mem_FL _ _ _).mpr ⟨(full_le s k hk).1, hkK, hk⟩
  set m := (FL K s.t s.top).idxOf k with hm
  have hml : m < nL s := List.idxOf_lt_length_iff.mpr hmem
  have hlt : (D - 1 - d) * nL s + m < r s := by
    unfold r
    calc (D - 1 - d) * nL s + m < (D - 1 - d) * nL s + nL s := by omega
      _ = (D - 1 - d + 1) * nL s := by ring
      _ ≤ D * nL s := Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨_, hlt⟩, ?_, ?_⟩
  · unfold jd; simp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hml, zero_add]
  · unfold kN; simp only
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hml, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hml, Option.getD_some]
    simp only [hm]; exact List.getElem_idxOf _

theorem unrev_step (hD : 1 ≤ D) (hK : 2 ≤ K) (s : St w N D K) (hs : Inv s) (hu : Unrev s) (q : Req w N)
    (ha : (q.addr : ℕ) / 64 < 2 ^ D) (v : Fin (r s) → ℕ) :
    Unrev (stepR s q (newR (kk s) (ee s q.addr) s.R v)) := by
  set a : ℕ := (q.addr : ℕ) with ha_def
  set j := jS s with hj_def
  show ∀ k, full (stepR s q (newR (kk s) (ee s a) s.R v)) k → ∀ e (he : e < (idsN s a k).length),
    locN s a ((idsN s a k)[e]) ≠ k →
    ∃ x ∈ (newR (kk s) (ee s a) s.R v).filter (fun x => jS s < x.1.val), x.1.val = k ∧ x.2.1 = e
  intro k hk e he hne
  by_cases hkj : k = j
  · exfalso
    have hmem2 : ∀ b ∈ idsN s a k, locN s a b = k := by
      intro b hb; unfold idsN at hb; rw [if_pos hkj, Finset.mem_sort, Finset.mem_filter] at hb; rw [hkj]; exact hb.2
    exact hne (hmem2 _ (List.getElem_mem _))
  -- k ≠ j: level k is untouched and was full
  have hj1 := jS_pos (by omega : 1 ≤ K) s
  have hfacts : j < k ∧ j ≠ K ∧ full s k ∧ k ≤ K := by
    have hkf := hk
    simp only [full, fullB, stepR, Bool.and_eq_true, decide_eq_true_eq] at hkf
    have hle := full_le _ k hk
    by_cases hA : s.t + 1 = 2 ^ (K - 1)
    · exfalso
      have hjK : j = K := jOf_top s.t hA
      simp only [if_pos hA, Nat.zero_mod] at hkf
      obtain ⟨h1, h2⟩ := hkf
      split_ifs at h2 with h3
      · simp only [decide_eq_true_eq] at h2
        have : 0 < 2 ^ (k - 1) := by positivity
        omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; omega
    · obtain ⟨hj1', hjK, hdj, hndj⟩ := jOf_facts s.t hs.ht hA
      simp only [hA, decide_false, Bool.or_false] at hkf
      have := (fullB_succ s.t s.top j hj1' hjK hdj hndj k).mp (by
        simp only [fullB, Bool.and_eq_true, decide_eq_true_eq]; exact hkf)
      rcases this with h | ⟨h1, h2⟩
      · exact absurd h hkj
      · exact ⟨h1, by omega, h2, hle.2⟩
  obtain ⟨hjk, hjK, hkfull, hkK⟩ := hfacts
  have hidk : idsN s a k = s.ids k := by
    unfold idsN; rw [if_neg hkj, if_neg (by omega)]
  have he' : e < (s.ids k).length := by rw [← hidk]; exact he
  have hb : (idsN s a k)[e] = (s.ids k)[e] := by simp only [hidk]
  rw [hb] at hne
  set b := (s.ids k)[e] with hb_def
  by_cases hlb : s.loc b = k
  · -- the block was on the path and was probed at level `k`
    have hpath : onPathB D a b = true := by
      by_contra hp
      apply hne
      unfold locN; rw [if_neg]; · exact hlb
      rintro (h | ⟨_, h | h⟩)
      · exact hp h
      · omega
      · omega
    obtain ⟨d, hd, hbd⟩ := (onPathB_iff a b).mp hpath
    obtain ⟨i, hi1, hi2⟩ := exists_probe s k hkfull hkK d hd
    refine ⟨(kk s i, ee s a i, v i), ?_, by show (kk s i).val = k; rw [kk_val, hi2], ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨mem_newR.mpr (Or.inr ⟨i, rfl⟩), by show jS s < (kk s i).val; rw [kk_val, hi2]; exact hjk⟩
    · show eeN s a i = e
      have hdd : D - 1 - jd s i = d := by rw [hi1]; omega
      unfold eeN
      rw [hdd, hbd, hi2, if_pos hlb, hb_def]
      exact (hs.hnodup k).idxOf_getElem e he'
  · obtain ⟨x, hx, hx1, hx2⟩ := hu k hkfull e he' hlb
    exact ⟨x, Finset.mem_filter.mpr ⟨mem_newR.mpr (Or.inl hx), by rw [hx1]; exact hjk⟩, hx1, hx2⟩

end PerfORAM.Abs

end


-- ===== Solutions.PerfORAM.ExecLem =====
section

set_option autoImplicit false

/-! # PerfORAM.ExecLem — generic `exec` lemmas for straight-line programs

Blocks of consecutive writes / reads, register preservation (`Keeps`), the stripped program
(`exec_sP`), and an invariant rule for `flatMap` programs (`exec_flatMap`). -/

namespace PerfORAM.Prog

open OblivRAM

variable {w K : ℕ}

/-! ### Register preservation -/

/-- The instruction never changes the registers in `P`. -/
def Keeps (P : Fin (K + 3) → Prop) : Ins w K → Prop
  | .rd _ u => ∀ r v i, P i → u r v i = r i
  | .wr _ _ u => ∀ r i, P i → u r i = r i

theorem exec_keeps (P : Fin (K + 3) → Prop) :
    ∀ (p : List (Ins w K)), (∀ x ∈ p, Keeps P x) → ∀ (r : Regs w K) (m : Mem w) (i : Fin (K + 3)), P i →
      (exec p r m).1 i = r i := by
  intro p
  induction p with
  | nil => intro _ r m i _; rfl
  | cons x p ih =>
    intro h r m i hi
    have hx := h x (List.mem_cons_self ..)
    have hp : ∀ y ∈ p, Keeps P y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases x with
    | rd a u => simp only [exec]; rw [ih hp _ _ i hi]; exact hx r _ i hi
    | wr a v u => simp only [exec]; rw [ih hp _ _ i hi]; exact hx r i hi

section strip
variable (Res : Fin (K + 3) → Prop) [DecidablePred Res]

theorem exec_sP : ∀ (p : List (Ins w K)), (∀ x ∈ p, Keeps Res x) →
    ∀ (r : Regs w K) (m : Mem w), strip Res r = r → exec (sP Res p) r m = exec p r m := by
  intro p
  induction p with
  | nil => intro _ r m _; rfl
  | cons x p ih =>
    intro h r m hr
    have hx := h x (List.mem_cons_self ..)
    have hp : ∀ y ∈ p, Keeps Res y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases x with
    | rd a u =>
      have hs : ∀ v, strip Res (u r v) = u r v := by
        intro v; funext i; unfold strip
        by_cases hi : Res i
        · rw [if_pos hi, hx r v i hi, ← hr]; unfold strip; rw [if_pos hi]
        · rw [if_neg hi]
      simp only [sP, List.map_cons, sI, exec, hr]
      rw [hs]
      have := ih hp (u r (m (a r))) m (hs _)
      simp only [sP] at this
      rw [this]
    | wr a v u =>
      have hs : strip Res (u r) = u r := by
        funext i; unfold strip
        by_cases hi : Res i
        · rw [if_pos hi, hx r i hi, ← hr]; unfold strip; rw [if_pos hi]
        · rw [if_neg hi]
      simp only [sP, List.map_cons, sI, exec, hr]
      rw [hs]
      have := ih hp (u r) (Function.update m (a r) (v r)) hs
      simp only [sP] at this
      rw [this]

end strip

/-! ### Blocks of writes and reads -/

theorem exec_writes (A : Regs w K → ℕ) (V : ℕ → Regs w K → Word w) :
    ∀ (n : ℕ) (r : Regs w K) (m : Mem w),
      exec ((List.range n).map fun i => Ins.wr (fun r => A r + i) (V i) id) r m =
        (r, fun a => if A r ≤ a ∧ a < A r + n then V (a - A r) r else m a,
          (List.range n).map fun i => (true, A r + i)) := by
  intro n
  induction n with
  | zero => intro r m; simp only [List.range_zero, List.map_nil, exec]; congr; funext a; simp
  | succ n ih =>
    intro r m
    rw [List.range_succ, List.map_append, exec_append, ih]
    simp only [List.map_cons, List.map_nil, exec, id, List.map_append]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext a
    simp only [Function.update_apply]
    by_cases h1 : a = A r + n
    · subst h1; simp
    · rw [if_neg h1]
      by_cases h2 : A r ≤ a ∧ a < A r + n
      · rw [if_pos h2, if_pos ⟨h2.1, by omega⟩]
      · rw [if_neg h2, if_neg (by omega)]

/-- Iterated register updates `g 0 := f 0, …, g (n-1) := f (n-1)`. -/
def updN (g : ℕ → Fin (K + 3)) (f : ℕ → Word w) : ℕ → Regs w K → Regs w K
  | 0, r => r
  | n + 1, r => Function.update (updN g f n r) (g n) (f n)

theorem updN_keep (g : ℕ → Fin (K + 3)) (f : ℕ → Word w) (Q : Regs w K → Prop)
    (hQ : ∀ i r v, Q r → Q (Function.update r (g i) v)) :
    ∀ n r, Q r → Q (updN g f n r) := by
  intro n; induction n with
  | zero => intro r h; exact h
  | succ n ih => intro r h; exact hQ _ _ _ (ih r h)

theorem updN_congr (g : ℕ → Fin (K + 3)) (f f' : ℕ → Word w) :
    ∀ n r, (∀ i, i < n → f i = f' i) → updN g f n r = updN g f' n r := by
  intro n; induction n with
  | zero => intro r _; rfl
  | succ n ih => intro r h; simp only [updN]; rw [ih r (fun i hi => h i (by omega)), h n (by omega)]

theorem exec_reads (A : Regs w K → ℕ) (C : Regs w K → Prop) [DecidablePred C] (g : ℕ → Fin (K + 3))
    (hA : ∀ i r v, A (Function.update r (g i) v) = A r) (hC : ∀ i r v, C (Function.update r (g i) v) ↔ C r) :
    ∀ (n : ℕ) (r : Regs w K) (m : Mem w),
      exec ((List.range n).map fun i => Ins.rd (fun r => A r + i)
          (fun r v => if C r then Function.update r (g i) v else r)) r m =
        (if C r then updN g (fun i => m (A r + i)) n r else r, m,
          (List.range n).map fun i => (false, A r + i)) := by
  intro n
  induction n with
  | zero => intro r m; simp only [List.range_zero, List.map_nil, exec]; split_ifs <;> rfl
  | succ n ih =>
    intro r m
    rw [List.range_succ, List.map_append, exec_append, ih]
    simp only [List.map_cons, List.map_nil, exec, List.map_append]
    by_cases hc : C r
    · have hA' : A (updN g (fun i => m (A r + i)) n r) = A r :=
        updN_keep g _ (fun x => A x = A r) (fun i x v hx => by show A _ = A r; rw [hA]; exact hx) n r rfl
      have hC' : C (updN g (fun i => m (A r + i)) n r) :=
        updN_keep g _ C (fun i x v hx => (hC i x v).mpr hx) n r hc
      simp only [if_pos hc, if_pos hC', hA', updN]
    · simp only [if_neg hc]

/-! ### `flatMap` programs with an invariant -/

theorem exec_flatMap {α : Type*} (g : α → List (Ins w K)) (I : ℕ → Regs w K → Mem w → Prop) (T : ℕ → Trace) :
    ∀ (L : List α) (base : ℕ) (r : Regs w K) (m : Mem w), I base r m →
      (∀ i (h : i < L.length) (r : Regs w K) (m : Mem w), I (base + i) r m →
        I (base + i + 1) (exec (g L[i]) r m).1 (exec (g L[i]) r m).2.1 ∧ (exec (g L[i]) r m).2.2 = T (base + i)) →
      I (base + L.length) (exec (L.flatMap g) r m).1 (exec (L.flatMap g) r m).2.1 ∧
        (exec (L.flatMap g) r m).2.2 = (List.range' base L.length).flatMap T := by
  intro L
  induction L with
  | nil => intro base r m h _; exact ⟨by simpa [exec] using h, rfl⟩
  | cons x L ih =>
    intro base r m h hs
    rw [List.flatMap_cons, exec_append]
    obtain ⟨h1, h2⟩ := hs 0 (by simp) r m (by simpa using h)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h1 h2
    obtain ⟨h3, h4⟩ := ih (base + 1) _ _ h1 (fun i hi r m hI => by
      have := hs (i + 1) (by simp; omega) r m (by rw [show base + (i + 1) = base + 1 + i by omega]; exact hI)
      simp only [List.getElem_cons_succ] at this
      rw [Nat.add_assoc base 1 i, Nat.add_comm 1 i, ← Nat.add_assoc]
      exact this)
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using h3, ?_⟩
    rw [h4, h2]
    simp [List.range'_succ]

end PerfORAM.Prog

end


-- ===== Solutions.PerfORAM.Frame =====
section

/-! # PerfORAM.Frame — exact security from a state-distribution invariant

If the real state after every history is `enc s ρ` with `ρ` uniform on `cons s`, and one access
maps that distribution to "a uniform trace from a public set `V`, then the next such state
distribution", the ORAM is perfectly secure (error `0`). -/

namespace PerfORAM

open OblivRAM

variable {w K N : ℕ}

theorem bind_congr_supp {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

/-- The ideal history with the simulated traces consumed from a list. -/
def idealL (A : Adversary w N) : ℕ → List Trace → (Fin N → Word w) → Hist w → Hist w
  | 0, _, _, h => h
  | T + 1, S, D, h =>
    let q := A h
    idealL A T S.tail (if q.isWrite then Function.update D q.addr q.data else D)
      (h ++ [(D q.addr, S.headD [])])

theorem idealRun_eq_idealL (A : Adversary w N) :
    ∀ (T : ℕ) (S : List Trace) (D : Fin N → Word w) (h : Hist w),
      idealRun A (fun i => S.getD i []) T D h = idealL A T (S.drop h.length) D h := by
  intro T
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro S D h
    simp only [idealRun, idealL]
    rw [ih]
    congr 2
    · simp [List.drop_drop, List.tail_drop, Nat.add_comm]
    · congr 2
      rw [List.headD_eq_head?_getD, List.head?_drop]
      simp [List.getD_eq_getElem?_getD]

section
variable {P : Type} (V : P → Finset Trace) (hV : ∀ p, (V p).Nonempty) (pstep : P → Trace → P)

/-- The simulator: one uniform element of the public set `V p` per access. -/
noncomputable def simL : ℕ → P → PMF (List Trace)
  | 0, _ => PMF.pure []
  | T + 1, p => (PMF.uniformOfFinset (V p) (hV p)).bind fun tr =>
      (simL T (pstep p tr)).map (tr :: ·)
end

theorem statSecure_of_sim (M : Machine w K) (fuel : ℕ)
    {St Hid P : Type} (enc : St → Hid → Regs w K × Mem w)
    (cons : St → Finset Hid) (hcons : ∀ s, (cons s).Nonempty)
    (Inv : St → Prop) (dat : St → Fin N → Word w)
    (pub : St → P) (V : P → Finset Trace) (hV : ∀ p, (V p).Nonempty)
    (step : St → Req w N → Trace → St) (pstep : P → Trace → P)
    (s0 : St) (hs0 : Inv s0)
    (henc0 : ∀ ρ ∈ cons s0, enc s0 ρ = ((fun _ => Word.zero w), (fun _ => Word.zero w)))
    (hdat0 : dat s0 = fun _ => Word.zero w)
    (hpub : ∀ s q tr, pub (step s q tr) = pstep (pub s) tr)
    (hInv : ∀ s q tr, Inv s → tr ∈ V (pub s) → Inv (step s q tr))
    (hdat : ∀ s q tr, Inv s → tr ∈ V (pub s) →
      dat (step s q tr) = if q.isWrite then Function.update (dat s) q.addr q.data else dat s)
    (hans : ∀ s q tr ρ', Inv s → tr ∈ V (pub s) → ρ' ∈ cons (step s q tr) →
      (enc (step s q tr) ρ').1 0 = dat s q.addr)
    (hstep : ∀ (O : Oracle w) s (q : Req w N), Inv s →
      (PMF.uniformOfFinset (cons s) (hcons s)).bind
          (fun ρ => M.run O fuel (setIn (enc s ρ).1 q.encode) (enc s ρ).2) =
        (PMF.uniformOfFinset (V (pub s)) (hV _)).bind fun tr =>
          (PMF.uniformOfFinset (cons (step s q tr)) (hcons _)).map fun ρ' =>
            some ((enc (step s q tr) ρ').1, (enc (step s q tr) ρ').2, tr)) :
    StatSecure N M fuel (fun _ => 0) := by
  classical
  -- main induction
  have key : ∀ (O : Oracle w) (A : Adversary w N) (T : ℕ) (s : St) (h : Hist w), Inv s →
      (PMF.uniformOfFinset (cons s) (hcons s)).bind
          (fun ρ => realRun M fuel O A T (enc s ρ).1 (enc s ρ).2 h) =
        (simL V hV pstep T (pub s)).map fun S => some (idealL A T S (dat s) h) := by
    intro O A T
    induction T with
    | zero =>
      intro s h _
      simp only [realRun, simL, PMF.pure_map, idealL]
      exact PMF.bind_const _ _
    | succ T ih =>
      intro s h hs
      simp only [realRun]
      rw [← PMF.bind_bind, hstep O s (A h) hs, PMF.bind_bind]
      simp only [simL, PMF.map_bind, PMF.map_comp]
      apply bind_congr_supp
      intro tr htr
      have htrV : tr ∈ V (pub s) := by
        simpa [PMF.mem_support_uniformOfFinset_iff] using htr
      rw [PMF.bind_map]
      simp only [Function.comp_def]
      have e2 : ∀ ρ' ∈ (PMF.uniformOfFinset (cons (step s (A h) tr)) (hcons _)).support,
          realRun M fuel O A T (enc (step s (A h) tr) ρ').1 (enc (step s (A h) tr) ρ').2
            (h ++ [((enc (step s (A h) tr) ρ').1 0, tr)]) =
          realRun M fuel O A T (enc (step s (A h) tr) ρ').1 (enc (step s (A h) tr) ρ').2
            (h ++ [(dat s (A h).addr, tr)]) := by
        intro ρ' hρ'
        rw [hans s (A h) tr ρ' hs htrV (by simpa [PMF.mem_support_uniformOfFinset_iff] using hρ')]
      rw [bind_congr_supp _ _ _ e2, ih _ _ (hInv s (A h) tr hs htrV), hpub, hdat s (A h) tr hs htrV]
      rfl
  refine ⟨fun T => simL V hV pstep T (pub s0), fun A T => ?_⟩
  have hreal : realExp M fuel A T =
      (simL V hV pstep T (pub s0)).map fun S => some (idealL A T S (dat s0) []) := by
    unfold realExp
    have : ∀ O : Oracle w, realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] =
        (simL V hV pstep T (pub s0)).map fun S => some (idealL A T S (dat s0) []) := by
      intro O
      rw [← key O A T s0 [] hs0]
      have : ∀ ρ ∈ (PMF.uniformOfFinset (cons s0) (hcons s0)).support,
          realRun M fuel O A T (enc s0 ρ).1 (enc s0 ρ).2 [] =
          realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] := by
        intro ρ hρ
        rw [henc0 ρ (by simpa [PMF.mem_support_uniformOfFinset_iff] using hρ)]
      rw [bind_congr_supp _ _ _ this, PMF.bind_const]
    simp_rw [this]
    exact PMF.bind_const _ _
  rw [hreal]
  unfold idealExp
  have e : (fun S : List Trace => some (idealL A T S (dat s0) [])) =
      fun S => some (idealRun A (fun i => S.getD i []) T (fun _ => Word.zero w) []) := by
    funext S; rw [idealRun_eq_idealL, hdat0]; rfl
  rw [e]
  intro E; simp

end PerfORAM

end


-- ===== Solutions.PerfORAM.Glue =====
section

set_option autoImplicit false

/-! # PerfORAM.Glue — the hidden state after a rebuild

Levels `k < j` are emptied, level `j` gets the permutation `e σ π` (a bijection in the ORP
permutation `π` for every `σ`), levels `k > j` keep `σ`. If the encoding `f` only looks at levels
`≥ j`, the encoding of the new hidden state is distributed as the encoding of a uniform element of
the consistent set of the filtered reveal set (`rebuild_uniform`). -/

namespace PerfORAM.Glue

open Equiv Finset

theorem map_uniform_fiber_eq {X Y : Type*} [DecidableEq Y] (Sx : Finset X) (hx : Sx.Nonempty)
    (g : X → Y) (Sy : Finset Y) (hy : Sy.Nonempty)
    (himg : ∀ x ∈ Sx, g x ∈ Sy)
    (hfib : ∀ y ∈ Sy, ∀ y' ∈ Sy, (Sx.filter (fun x => g x = y)).card = (Sx.filter (fun x => g x = y')).card) :
    (PMF.uniformOfFinset Sx hx).map g = PMF.uniformOfFinset Sy hy := by
  obtain ⟨y0, hy0⟩ := hy
  exact map_uniform_const_fiber Sx hx g Sy ⟨y0, hy0⟩ _ himg fun y hy => hfib y hy y0 hy0

variable {K : ℕ} (n : Fin (K + 1) → ℕ)

theorem sat_congr {σ τ : Hid n} {x : Fin (K + 1) × ℕ × ℕ} (h : σ x.1 = τ x.1) : Sat n σ x ↔ Sat n τ x := by
  unfold Sat; rw [h]

theorem mem_consR {R : Finset (Fin (K + 1) × ℕ × ℕ)} {σ : Hid n} : σ ∈ consR n R ↔ ∀ x ∈ R, Sat n σ x := by
  classical simp [consR]

theorem validR_sub {R R' : Finset (Fin (K + 1) × ℕ × ℕ)} (h : ValidR n R) (hs : R' ⊆ R) : ValidR n R' :=
  ⟨fun x hx => h.1 x (hs hx), fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩

/-- Levels below `j` reset to the identity. -/
def nrm (j : Fin (K + 1)) (τ : Hid n) : Hid n := fun k => if k < j then 1 else τ k

/-- Take levels `< j` from `x`, the rest from `y`. -/
def spl (j : Fin (K + 1)) (x y : Hid n) : Hid n := fun k => if k < j then x k else y k

/-- Take levels `> j` from `y`, the rest from `x`. -/
def splG (j : Fin (K + 1)) (x y : Hid n) : Hid n := fun k => if j < k then y k else x k

section
variable (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (j : Fin (K + 1))

noncomputable def Gset : Finset (Hid n) := by
  classical exact (consR n (R1.filter fun x => j < x.1)).filter fun τ => ∀ k, k < j → τ k = 1

theorem mem_Gset {τ : Hid n} : τ ∈ Gset n R1 j ↔
    (∀ x ∈ R1, j < x.1 → Sat n τ x) ∧ ∀ k, k < j → τ k = 1 := by
  classical
  simp only [Gset, mem_filter, mem_consR]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun x hx hj => h1 x ⟨hx, hj⟩, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun x hx => h1 x hx.1 hx.2, h2⟩

theorem nrm_mem {τ : Hid n} (hτ : τ ∈ consR n (R1.filter fun x => j < x.1)) : nrm n j τ ∈ Gset n R1 j := by
  rw [mem_Gset]
  rw [mem_consR] at hτ
  refine ⟨fun x hx hj => ?_, fun k hk => by simp [nrm, hk]⟩
  rw [sat_congr n (τ := τ) (by simp [nrm, not_lt.mpr hj.le])]
  exact hτ x (mem_filter.mpr ⟨hx, hj⟩)

theorem Gset_nonempty (hR : ValidR n R1) : (Gset n R1 j).Nonempty := by
  classical
  obtain ⟨τ, hτ⟩ := consR_nonempty (validR_sub n hR (filter_subset (fun x => j < x.1) R1))
  exact ⟨_, nrm_mem n R1 j hτ⟩

theorem map_nrm (hR : ValidR n R1) :
    (PMF.uniformOfFinset (consS n (R1.filter fun x => j < x.1)) (consS_nonempty n _)).map (nrm n j) =
      PMF.uniformOfFinset (Gset n R1 j) (Gset_nonempty n R1 j hR) := by
  classical
  have hv := validR_sub n hR (filter_subset (fun x => j < x.1) R1)
  suffices key : ∀ (S : Finset (Hid n)) (hS : S.Nonempty), S = consR n (R1.filter fun x => j < x.1) →
      (PMF.uniformOfFinset S hS).map (nrm n j) = PMF.uniformOfFinset (Gset n R1 j) (Gset_nonempty n R1 j hR) from
    key _ _ (consS_eq n hv)
  intro S hS hc
  subst hc
  apply map_uniform_fiber_eq
  · intro x hx; exact nrm_mem n R1 j hx
  · intro y hy y' hy'
    rw [mem_Gset] at hy hy'
    apply Finset.card_nbij' (spl n j · y') (spl n j · y)
    · intro x hx
      simp only [mem_coe, mem_filter, mem_consR] at hx ⊢
      refine ⟨fun z hz => ?_, ?_⟩
      · have hz' := hz.2
        rw [sat_congr n (τ := y') (by simp [spl, not_lt.mpr hz'.le])]
        exact hy'.1 z hz.1 hz'
      · funext k; simp only [nrm, spl]; split_ifs with h
        · exact (hy'.2 k h).symm
        · rfl
    · intro x hx
      simp only [mem_coe, mem_filter, mem_consR] at hx ⊢
      refine ⟨fun z hz => ?_, ?_⟩
      · have hz' := hz.2
        rw [sat_congr n (τ := y) (by simp [spl, not_lt.mpr hz'.le])]
        exact hy.1 z hz.1 hz'
      · funext k; simp only [nrm, spl]; split_ifs with h
        · exact (hy.2 k h).symm
        · rfl
    · intro x hx
      simp only [mem_coe, mem_filter] at hx
      funext k; simp only [spl]; split_ifs with h
      · rfl
      · have := congrFun hx.2 k; simp only [nrm, if_neg h] at this; exact this.symm
    · intro x hx
      simp only [mem_coe, mem_filter] at hx
      funext k; simp only [spl]; split_ifs with h
      · rfl
      · have := congrFun hx.2 k; simp only [nrm, if_neg h] at this; exact this.symm

variable (e : Hid n → Perm (Fin (n j)) → Perm (Fin (n j))) (he : ∀ σ, Function.Bijective (e σ))

/-- The hidden state after the rebuild of level `j`. -/
def Φ (σ : Hid n) (π : Perm (Fin (n j))) : Hid n := Function.update σ j (e σ π)

theorem Φ_ne (σ : Hid n) (π : Perm (Fin (n j))) (k : Fin (K + 1)) (hk : k ≠ j) : Φ n j e σ π k = σ k := by
  unfold Φ; rw [Function.update_of_ne hk]

theorem Φ_j (σ : Hid n) (π : Perm (Fin (n j))) : Φ n j e σ π j = e σ π := by
  unfold Φ; rw [Function.update_self]

include he in
theorem map_Φ (hR : ValidR n R1) :
    (PMF.uniformOfFinset (consR n R1 ×ˢ (univ : Finset (Perm (Fin (n j)))))
        ((consR_nonempty hR).product univ_nonempty)).map (fun p => nrm n j (Φ n j e p.1 p.2)) =
      PMF.uniformOfFinset (Gset n R1 j) (Gset_nonempty n R1 j hR) := by
  classical
  let inv : Hid n → Perm (Fin (n j)) → Perm (Fin (n j)) := fun σ y => Function.surjInv (he σ).2 y
  have hinv : ∀ σ y, e σ (inv σ y) = y := fun σ y => Function.surjInv_eq (he σ).2 y
  apply map_uniform_fiber_eq
  · rintro ⟨σ, π⟩ hx
    rw [mem_product] at hx
    have hσ := (mem_consR n).mp hx.1
    rw [mem_Gset]
    refine ⟨fun x hx hj => ?_, fun k hk => by simp [nrm, hk]⟩
    rw [sat_congr n (τ := σ) (by
      simp only [nrm, not_lt.mpr hj.le, if_false]; exact Φ_ne n j e σ π _ (ne_of_gt hj))]
    exact hσ x hx
  · intro y hy y' hy'
    rw [mem_Gset] at hy hy'
    -- fibre condition, unpacked
    have hfibr : ∀ (yy : Hid n) (σ : Hid n) (π : Perm (Fin (n j))), (∀ k, k < j → yy k = 1) →
        (nrm n j (Φ n j e σ π) = yy ↔ (∀ k, j < k → σ k = yy k) ∧ e σ π = yy j) := by
      intro yy σ π hyy
      constructor
      · intro h
        refine ⟨fun k hk => ?_, ?_⟩
        · have := congrFun h k
          simp only [nrm, not_lt.mpr hk.le, if_false] at this
          rwa [Φ_ne n j e σ π k (ne_of_gt hk)] at this
        · have := congrFun h j
          simp only [nrm, lt_irrefl, if_false] at this
          rwa [Φ_j] at this
      · rintro ⟨h1, h2⟩
        funext k
        simp only [nrm]
        split_ifs with hk
        · exact (hyy k hk).symm
        · rcases lt_or_eq_of_le (not_lt.mp hk) with hk' | rfl
          · rw [Φ_ne n j e σ π k (ne_of_gt hk')]; exact h1 k hk'
          · rw [Φ_j]; exact h2
    apply Finset.card_nbij' (fun p => (splG n j p.1 y', inv (splG n j p.1 y') (y' j)))
      (fun p => (splG n j p.1 y, inv (splG n j p.1 y) (y j)))
    · rintro ⟨σ, π⟩ hx
      simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true] at hx ⊢
      rw [hfibr y' _ _ hy'.2]
      refine ⟨(mem_consR n).mpr fun z hz => ?_, fun k hk => by simp [splG, hk], hinv _ _⟩
      by_cases hzj : j < z.1
      · rw [sat_congr n (τ := y') (by simp [splG, hzj])]; exact hy'.1 z hz hzj
      · rw [sat_congr n (τ := σ) (by simp [splG, hzj])]; exact (mem_consR n).mp hx.1 z hz
    · rintro ⟨σ, π⟩ hx
      simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true] at hx ⊢
      rw [hfibr y _ _ hy.2]
      refine ⟨(mem_consR n).mpr fun z hz => ?_, fun k hk => by simp [splG, hk], hinv _ _⟩
      by_cases hzj : j < z.1
      · rw [sat_congr n (τ := y) (by simp [splG, hzj])]; exact hy.1 z hz hzj
      · rw [sat_congr n (τ := σ) (by simp [splG, hzj])]; exact (mem_consR n).mp hx.1 z hz
    · rintro ⟨σ, π⟩ hx
      simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true] at hx
      rw [hfibr y _ _ hy.2] at hx
      have hs : splG n j (splG n j σ y') y = σ := by
        funext k; simp only [splG]; split_ifs with hk
        · exact (hx.2.1 k hk).symm
        · rfl
      simp only [hs, Prod.mk.injEq, true_and]
      apply (he σ).1
      rw [hinv, hx.2.2]
    · rintro ⟨σ, π⟩ hx
      simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true] at hx
      rw [hfibr y' _ _ hy'.2] at hx
      have hs : splG n j (splG n j σ y) y' = σ := by
        funext k; simp only [splG]; split_ifs with hk
        · exact (hx.2.1 k hk).symm
        · rfl
      simp only [hs, Prod.mk.injEq, true_and]
      apply (he σ).1
      rw [hinv, hx.2.2]

include he in
/-- **Rebuild.** For an encoding that ignores levels `< j`, the new hidden state is as good as a
uniform element of the consistent set of the reveals above `j`. -/
theorem rebuild_uniform (hR : ValidR n R1) {β : Type*} (f : Hid n → β)
    (hf : ∀ τ, f (nrm n j τ) = f τ) :
    (PMF.uniformOfFinset (consR n R1) (consR_nonempty hR)).bind
        (fun σ => (PMF.uniformOfFintype (Perm (Fin (n j)))).map fun π => f (Φ n j e σ π)) =
      (PMF.uniformOfFinset (consS n (R1.filter fun x => j < x.1)) (consS_nonempty n _)).map f := by
  classical
  have e1 : (PMF.uniformOfFinset (consR n R1) (consR_nonempty hR)).bind
        (fun σ => (PMF.uniformOfFintype (Perm (Fin (n j)))).map fun π => f (Φ n j e σ π)) =
      ((PMF.uniformOfFinset (consR n R1 ×ˢ (univ : Finset (Perm (Fin (n j)))))
        ((consR_nonempty hR).product univ_nonempty)).map (fun p => nrm n j (Φ n j e p.1 p.2))).map f := by
    rw [uniform_product _ _ (consR_nonempty hR) univ_nonempty, PMF.map_comp, PMF.map_bind]
    congr 1; funext σ
    rw [PMF.map_comp]
    simp only [Function.comp_def, hf]
    rfl
  have e2 : (PMF.uniformOfFinset (consS n (R1.filter fun x => j < x.1)) (consS_nonempty n _)).map f =
      ((PMF.uniformOfFinset (consS n (R1.filter fun x => j < x.1)) (consS_nonempty n _)).map (nrm n j)).map f := by
    rw [PMF.map_comp]; simp only [Function.comp_def, hf]
  rw [e1, e2, map_Φ n R1 j e he hR, map_nrm n R1 j hR]

end

section access
variable {R : Finset (Fin (K + 1) × ℕ × ℕ)} {r : ℕ} (kk : Fin r → Fin (K + 1)) (ee : Fin r → ℕ)
  (he : ∀ i, ee i < n (kk i)) (j : Fin (K + 1))
  (e : Hid n → Perm (Fin (n j)) → Perm (Fin (n j))) (hbij : ∀ σ, Function.Bijective (e σ))

include hbij in
/-- **One access.** Reveal (`reveal_uniform`) followed by the rebuild of level `j`
(`rebuild_uniform`). -/
theorem access_glue (hR : ValidR n R)
    (hfresh : ∀ i, ∀ x ∈ R, x.1 = kk i → x.2.1 ≠ ee i)
    (hdist : ∀ i i', kk i = kk i' → ee i = ee i' → i = i')
    (hV : (Vpub kk n R).Nonempty)
    {β : Type*} (out : (Fin r → ℕ) → Hid n → β) (hout : ∀ v τ, out v (nrm n j τ) = out v τ)
    (RUN : Hid n → PMF β)
    (hrun : ∀ σ ∈ consR n R, RUN σ =
      (PMF.uniformOfFintype (Perm (Fin (n j)))).map fun π => out (rev kk ee he σ) (Φ n j e σ π)) :
    (PMF.uniformOfFinset (consS n R) (consS_nonempty n R)).bind RUN =
      (PMF.uniformOfFinset (Vpub kk n R) hV).bind fun v =>
        (PMF.uniformOfFinset (consS n ((newR kk ee R v).filter fun x => j < x.1)) (consS_nonempty n _)).map
          (out v) := by
  classical
  have hc : ∀ (S : Finset (Hid n)) (hS : S.Nonempty), S = consR n R →
      (PMF.uniformOfFinset S hS).bind RUN = (PMF.uniformOfFinset (consR n R) (consR_nonempty hR)).bind RUN := by
    intro S hS h; subst h; rfl
  rw [hc _ _ (consS_eq n hR)]
  rw [bind_congr_supp _ _ (fun σ => (PMF.uniformOfFintype (Perm (Fin (n j)))).map
      fun π => out (rev kk ee he σ) (Φ n j e σ π)) (fun σ hσ => hrun σ (by
        simpa [PMF.mem_support_uniformOfFinset_iff] using hσ))]
  have e1 : (PMF.uniformOfFinset (consR n R) (consR_nonempty hR)).bind (fun σ =>
      (PMF.uniformOfFintype (Perm (Fin (n j)))).map fun π => out (rev kk ee he σ) (Φ n j e σ π)) =
      ((PMF.uniformOfFinset (consR n R) (consR_nonempty hR)).map (fun σ => (rev kk ee he σ, σ))).bind
        (fun p => (PMF.uniformOfFintype (Perm (Fin (n j)))).map fun π => out p.1 (Φ n j e p.2 π)) := by
    rw [PMF.bind_map]; rfl
  rw [e1, reveal_uniform he hR hfresh hdist hV, PMF.bind_bind]
  apply bind_congr_supp
  intro v hv
  have hv' : v ∈ Vpub kk n R := by simpa [PMF.mem_support_uniformOfFinset_iff] using hv
  have hval := valid_newR he hR hfresh hdist hv'
  rw [PMF.bind_map]
  simp only [Function.comp_def]
  have hc2 : ∀ (S : Finset (Hid n)) (hS : S.Nonempty), S = consR n (newR kk ee R v) →
      (PMF.uniformOfFinset S hS).bind (fun σ => (PMF.uniformOfFintype (Perm (Fin (n j)))).map
        fun π => out v (Φ n j e σ π)) =
      (PMF.uniformOfFinset (consR n (newR kk ee R v)) (consR_nonempty hval)).bind (fun σ =>
        (PMF.uniformOfFintype (Perm (Fin (n j)))).map fun π => out v (Φ n j e σ π)) := by
    intro S hS h; subst h; rfl
  rw [hc2 _ _ (consS_eq n hval)]
  exact rebuild_uniform n _ j e hbij hval (out v) (hout v)

end access

end PerfORAM.Glue

end


-- ===== Solutions.PerfORAM.LookSem =====
section

set_option autoImplicit false

/-! # PerfORAM.LookSem — U3c: semantics of the lookup program

For `σ ∈ consR s.R`, the (stripped) lookup program run on `encM s init σ` with the request in
registers `0,1,2`:
* reads at probe `n` the slot `revS σ n` (= `rev σ n`), so the trace is `trL s a (revS σ)`;
* leaves the memory `mAt D (D·nL)`: `encM`, root tag/id written, every probed slot consumed,
  unit slot `d` holding the path block of depth `d` (`uRec d`);
* answers `s.dat a` in register `rAns`, and changes only `rA, rS, rP, rAns, F`. -/

namespace PerfORAM.Look

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach OblivRAMLib.CExt

variable {w N D K : ℕ}

/-! ### Definitions -/

section defs
variable (s : St w N D K) (σ : Hid (nn D K)) (q : Req w N) (init : Bool)

variable (D) in
/-- Path block handled at depth index `jd` (depth `D - 1 - jd`). -/
def bj (jd : ℕ) : ℕ := pid D q.addr (D - 1 - jd)

/-- Fresh live record of block `b` (registers `F` after `fresh b`). -/
def frRec (b : ℕ) : R72 w := fun i => if i.val = 1 then wN w 1 else if i.val = 2 then wN w b else z w

/-- The record of block `b` fetched by the lookup. -/
noncomputable def fdRec (b : ℕ) : R72 w := if s.loc b ≠ 0 then liveRec s σ b (ptrOf s σ b).2 else frRec b

/-- `F` at depth index `jd` after `m` probes of that depth. -/
noncomputable def Fcur (jd m : ℕ) : R72 w :=
  if s.loc (bj D q jd) ≠ 0 ∧ (FL K s.t s.top).idxOf (s.loc (bj D q jd)) < m then fdRec s σ (bj D q jd)
  else frRec (bj D q jd)

def Fv (r : Rg w) : R72 w := fun i => r (fR i.val)

/-- Register invariant at depth index `jd` after `m` probes of that depth. -/
def RI (jd m : ℕ) (r : Rg w) : Prop :=
  r 0 = q.encode 0 ∧ r 1 = q.encode 1 ∧ r 2 = q.encode 2 ∧
    r rA = wN w (ptrOf s σ (bj D q jd)).1 ∧ r rS = wN w (ptrOf s σ (bj D q jd)).2 ∧ Fv r = Fcur s σ q jd m

/-- Slot revealed by probe `n`. -/
def revS (n : ℕ) : ℕ := slotOf σ (kN s n) (eeN s q.addr n)

/-- Base address of the slot probed by probe `n`. -/
def slB (n : ℕ) : ℕ := lvB D (kN s n) + 72 * revS s σ q n

/-- Unit record of depth `d`. -/
noncomputable def uRec (d i : ℕ) : Word w :=
  if d = 0 ∧ q.isWrite = true ∧ i = 8 + (q.addr : ℕ) % 64 then q.data
  else fdRec s σ (pid D q.addr d) ⟨i % 72, Nat.mod_lt _ (by norm_num)⟩

open Classical in
/-- Memory after the root, `u` depth rounds and `n` probes. -/
noncomputable def mAt (u n : ℕ) : Mem w := fun a =>
  if a = Rt + 1 ∨ a = Rt + 2 then wN w 1
  else if Ub ≤ a ∧ a < Ub + 72 * D ∧ D - 1 - (a - Ub) / 72 < u then uRec s σ q ((a - Ub) / 72) ((a - Ub) % 72)
  else if ∃ i, i < n ∧ slB s σ q i ≤ a ∧ a < slB s σ q i + 72 then
    (if (a - Ub) % 72 = 1 then wN w 3 else z w)
  else encM s init σ a

/-! Traces. -/

/-- Trace of probe `n` revealing slot `v`. -/
def pT (n v : ℕ) : Trace :=
  (false, dpB D K (kN s n) + (D * age K s.t (kN s n) + jd s n)) ::
    ((List.range 72).map (fun i => (false, lvB D (kN s n) + 72 * v + i)) ++
      (List.range 72).map (fun i => (true, lvB D (kN s n) + 72 * v + i)))

variable (D) in
def uT (jd : ℕ) : Trace := (List.range 72).map fun i => (true, Ub + 72 * (D - 1 - jd) + i)

def rootT : Trace := (List.range 72).map (fun i => (false, Rt + i)) ++ [(true, Rt + 1), (true, Rt + 2)]

/-- Trace of the lookup for reveal vector `v`. -/
def trL (v : ℕ → ℕ) : Trace :=
  rootT ++ (List.range' 0 D).flatMap fun jd =>
    (List.range' (jd * nL s) (nL s)).flatMap (fun n => pT s n (v n)) ++ uT D jd

end defs

/-! ### Small facts -/

theorem fR_val (i : ℕ) : (fR i).val = 600 + i % 72 := rfl

theorem fR_mod (i : ℕ) : fR (i % 72) = fR i := Fin.ext (by simp [fR_val])

theorem wN_zero : wN w 0 = z w := Fin.ext (Nat.zero_mod _)

theorem updN_fR (f : ℕ → Word w) : ∀ (n : ℕ), n ≤ 72 → ∀ (r : Rg w) (j : Fin 1024),
    updN fR f n r j = if 600 ≤ j.val ∧ j.val < 600 + n then f (j.val - 600) else r j := by
  intro n
  induction n with
  | zero => intro _ r j; simp [updN]
  | succ n ih =>
    intro hn r j
    simp only [updN, Function.update_apply]
    by_cases hj : j = fR n
    · subst hj; simp [fR_val, Nat.mod_eq_of_lt (show n < 72 by omega)]
    · rw [if_neg hj, ih (by omega)]
      have : j.val ≠ 600 + n := fun h => hj (Fin.ext (by rw [fR_val, Nat.mod_eq_of_lt (show n < 72 by omega)]; exact h))
      by_cases h2 : 600 ≤ j.val ∧ j.val < 600 + n
      · rw [if_pos h2, if_pos ⟨h2.1, by omega⟩]
      · rw [if_neg h2, if_neg (by omega)]

theorem Fv_updN (f : ℕ → Word w) (r : Rg w) : Fv (updN fR f 72 r) = fun i => f i.val := by
  funext i; have hi : i.val < 72 := i.2
  unfold Fv; rw [updN_fR f 72 le_rfl, fR_val, Nat.mod_eq_of_lt hi, if_pos (by omega)]; simp

/-! ### Hypotheses -/

/-- Standing hypotheses of the lookup semantics. -/
structure LH (s : St w N D K) (σ : Hid (nn D K)) (q : Req w N) : Prop where
  hD : 1 ≤ D
  hK : 1 ≤ K
  hs : Inv s
  hu : Unrev s
  hdI : DatI s
  hσ : σ ∈ consR (nn D K) s.R
  ha : (q.addr : ℕ) / 64 < 2 ^ D
  hNw : N < 2 ^ w
  hKw : K < 2 ^ w
  hnw : D * 2 ^ K < 2 ^ w
  hw : 1 < 2 ^ w

section lemmas
variable {s : St w N D K} {σ : Hid (nn D K)} {q : Req w N}

theorem slotOf_lt (k e : ℕ) (hk : k ≤ K) (he : e < D * 2 ^ k) : slotOf σ k e < D * 2 ^ k := by
  unfold slotOf; rw [dif_pos ⟨by omega, he⟩]; exact (σ _ _).isLt

theorem slotOf_inj (k e e' : ℕ) (hk : k ≤ K) (he : e < D * 2 ^ k) (he' : e' < D * 2 ^ k)
    (h : slotOf σ k e = slotOf σ k e') : e = e' := by
  unfold slotOf at h; rw [dif_pos ⟨by omega, he⟩, dif_pos ⟨by omega, he'⟩] at h
  exact congrArg Fin.val ((σ _).injective (Fin.ext h))

theorem elemOf_slotOf (k e : ℕ) (hk : k ≤ K) (he : e < D * 2 ^ k) : elemOf σ k (slotOf σ k e) = e := by
  have hl := slotOf_lt (σ := σ) k e hk he
  unfold elemOf; rw [dif_pos ⟨by omega, hl⟩]
  unfold slotOf; simp only [dif_pos (show k < K + 1 ∧ e < D * 2 ^ k from ⟨by omega, he⟩)]
  simp

theorem sigma_val (k : Fin (K + 1)) (e : ℕ) (h : e < nn D K k) : (σ k ⟨e, h⟩).val = slotOf σ k.val e := by
  unfold slotOf; rw [dif_pos ⟨k.2, h⟩]

theorem rev_eq (H : LH s σ q) (i : Fin (Abs.r s)) :
    rev (kk s) (ee s q.addr) (fun i => ee_lt s H.hs q.addr i) σ i = revS s σ q i := by
  unfold rev; rw [sigma_val, kk_val]; rfl

theorem lvB_sub (k p x : ℕ) : lvB D k + 72 * p + x = Ub + (72 * (D * (2 ^ k - 1) + p) + x) := by
  unfold lvB; ring

theorem lvB_one : lvB D 1 = Ub + 72 * D := by unfold lvB; simp

theorem slot_addr_inj (hD : 1 ≤ D) {k k' p p' x x' : ℕ} (hp : p < D * 2 ^ k)
    (hp' : p' < D * 2 ^ k') (hx : x < 72) (hx' : x' < 72)
    (h : lvB D k + 72 * p + x = lvB D k' + 72 * p' + x') : k = k' ∧ p = p' ∧ x = x' := by
  rw [lvB_sub, lvB_sub] at h
  have h1 : D * (2 ^ k - 1) + p = D * (2 ^ k' - 1) + p' := by omega
  have hk : k = k' := by rw [← lvOf_eq D hD k p hp, ← lvOf_eq D hD k' p' hp', h1]
  subst hk
  refine ⟨rfl, by omega, by omega⟩

theorem kN_le_K (n : ℕ) : kN s n ≤ K := by
  unfold kN
  rw [List.getD_eq_getElem?_getD]
  rcases h : (FL K s.t s.top)[n % nL s]? with _ | k
  · simp
  · simp only [Option.getD_some]
    exact ((mem_FL _ _ _).mp (List.mem_of_getElem? h)).2.1

theorem slotOf_lt' (hD : 1 ≤ D) (k e : ℕ) (hk : k ≤ K) : slotOf σ k e < D * 2 ^ k := by
  unfold slotOf; split_ifs with h
  · exact (σ _ _).isLt
  · positivity

theorem slB_le (hD : 1 ≤ D) (n : ℕ) : Ub ≤ slB s σ q n ∧ slB s σ q n + 72 ≤ lvB D (K + 1) := by
  have h1 := kN_le_K (s := s) n
  have h2 := slotOf_lt' (σ := σ) hD (kN s n) (eeN s q.addr n) h1
  have h3 := lvB_mono (D := D) (show kN s n + 1 ≤ K + 1 by omega)
  have h4 := lvB_succ (D := D) (kN s n)
  unfold slB revS
  refine ⟨by unfold lvB; omega, ?_⟩
  have : 72 * slotOf σ (kN s n) (eeN s q.addr n) + 72 ≤ 72 * (D * 2 ^ kN s n) := by omega
  omega

theorem eeN_lt (H : LH s σ q) (n : ℕ) (hn : n < Abs.r s) : eeN s q.addr n < D * 2 ^ (kN s n) := by
  have := ee_lt s H.hs q.addr ⟨n, hn⟩
  unfold nn at this; rw [kk_val] at this; exact this

theorem revS_lt (H : LH s σ q) (n : ℕ) (hn : n < Abs.r s) : revS s σ q n < D * 2 ^ (kN s n) :=
  slotOf_lt _ _ (kN_le s ⟨n, hn⟩).2 (eeN_lt H n hn)

theorem slB_ge (H : LH s σ q) (n : ℕ) (hn : n < Abs.r s) : lvB D 1 ≤ slB s σ q n := by
  have := lvB_mono (D := D) (show 1 ≤ kN s n from (kN_le s ⟨n, hn⟩).1)
  unfold slB; omega

theorem slB_inj (H : LH s σ q) {n n' x x' : ℕ} (hn : n < Abs.r s) (hn' : n' < Abs.r s)
    (hx : x < 72) (hx' : x' < 72) (h : slB s σ q n + x = slB s σ q n' + x') : n = n' := by
  unfold slB at h
  obtain ⟨hk, hp, -⟩ := slot_addr_inj H.hD (revS_lt H n hn) (revS_lt H n' hn') hx hx' h
  unfold revS at hp
  rw [hk] at hp
  have he := slotOf_inj _ _ _ (kN_le s ⟨n', hn'⟩).2 (hk ▸ eeN_lt H n hn) (eeN_lt H n' hn') hp
  have := hdist s H.hs q.addr H.ha ⟨n, hn⟩ ⟨n', hn'⟩ (Fin.ext (by rw [kk_val, kk_val]; exact hk)) he
  exact congrArg Fin.val this

theorem dp_gt : lvB D (K + 1) < dpB D K 1 := by unfold dpB DPb W3b Wb; omega

theorem mAt_slot (H : LH s σ q) (init : Bool) (u c n x : ℕ) (hn : n < Abs.r s) (hc : c ≤ n) (hx : x < 72) :
    mAt s σ q init u c (slB s σ q n + x) = encM s init σ (slB s σ q n + x) := by
  have h1 := slB_ge H n hn
  have h2 := lvB_one (D := D)
  unfold mAt
  rw [if_neg (by unfold Rt Ub at *; omega), if_neg (by omega), if_neg]
  rintro ⟨i, hi, hl, hr⟩
  have := slB_inj H (n := i) (n' := n) (by omega) hn (x := slB s σ q n + x - slB s σ q i) (by omega) hx (by omega)
  omega

theorem mAt_dp (H : LH s σ q) (init : Bool) (u c k y : ℕ) (hk : 1 ≤ k) :
    mAt s σ q init u c (dpB D K k + y) = encM s init σ (dpB D K k + y) := by
  have h0 : dpB D K 1 ≤ dpB D K k := by
    unfold dpB
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have : D * (2 ^ 1 - 2) ≤ D * (2 ^ k - 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h1 := dp_gt (D := D) (K := K)
  have h2 := lvB_mono (D := D) (show 1 ≤ K + 1 by omega)
  have h3 := lvB_one (D := D)
  unfold mAt
  rw [if_neg (by unfold Rt Ub at *; omega), if_neg (by omega), if_neg]
  rintro ⟨i, -, -, hr⟩
  have := slB_le (s := s) (σ := σ) (q := q) H.hD i
  omega

theorem not_revd (H : LH s σ q) (n : ℕ) (hn : n < Abs.r s) : ¬ revd s (kN s n) (revS s σ q n) := by
  rintro ⟨x, hx, hk, hp⟩
  obtain ⟨hxl, hxs⟩ := (Glue.mem_consR (nn D K)).mp H.hσ x hx
  rw [sigma_val, hk, hp] at hxs
  have hxl' : x.2.1 < D * 2 ^ kN s n := by unfold nn at hxl; rw [hk] at hxl; exact hxl
  have he := slotOf_inj _ _ _ (kN_le s ⟨n, hn⟩).2 hxl' (eeN_lt H n hn) hxs
  exact hfresh s H.hs q.addr ⟨n, hn⟩ x hx (Fin.ext (by rw [kk_val]; exact hk)) he

/-- The record in the slot of a probe that finds its block. -/
theorem encM_found (H : LH s σ q) (init : Bool) (n : ℕ) (hn : n < Abs.r s)
    (hloc : s.loc (pid D q.addr (D - 1 - jd s n)) = kN s n) (x : ℕ) (hx : x < 72) :
    encM s init σ (slB s σ q n + x) =
      liveRec s σ (pid D q.addr (D - 1 - jd s n)) (revS s σ q n) ⟨x, hx⟩ := by
  have hkl : 1 ≤ kN s n ∧ kN s n ≤ K := kN_le s ⟨n, hn⟩
  unfold slB
  rw [encM_lv s init σ H.hD _ _ x hkl.1 hkl.2 (revS_lt H n hn) hx, if_pos (kN_full s ⟨n, hn⟩)]
  unfold slotRec
  rw [if_neg (not_revd H n hn)]
  set b := pid D q.addr (D - 1 - jd s n)
  have hb0 : s.loc b ≠ 0 := by rw [hloc]; omega
  have hmem := H.hs.hmem b hb0
  rw [hloc] at hmem
  have hee : eeN s q.addr n = (s.ids (kN s n)).idxOf b := by unfold eeN; rw [if_pos hloc]
  have hel : elemOf σ (kN s n) (revS s σ q n) = (s.ids (kN s n)).idxOf b := by
    unfold revS; rw [elemOf_slotOf _ _ hkl.2 (eeN_lt H n hn), hee]
  rw [hel, if_pos (List.idxOf_lt_length_iff.mpr hmem)]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hmem)]
  simp [List.getElem_idxOf]

theorem kN_eq (jd m : ℕ) (hm : m < nL s) : kN s (jd * nL s + m) = (FL K s.t s.top)[m]'hm := by
  unfold kN
  rw [show (jd * nL s + m) % nL s = m by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; rfl

theorem jd_eq (jd m : ℕ) (hm : m < nL s) : Abs.jd s (jd * nL s + m) = jd := by
  unfold Abs.jd
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm, Nat.add_zero]

theorem n_lt_r (jd m : ℕ) (hjd : jd < D) (hm : m < nL s) : jd * nL s + m < Abs.r s := by
  unfold Abs.r
  have : (jd + 1) * nL s ≤ D * nL s := Nat.mul_le_mul_right _ hjd
  rw [Nat.succ_mul] at this; omega

theorem ptr_fst_lt (H : LH s σ q) (b : ℕ) : (ptrOf s σ b).1 < 2 ^ w := by
  unfold ptrOf; split_ifs with h
  · exact Nat.two_pow_pos w
  · have := (H.hs.hloc b h).2.1; simp only; have := H.hKw; omega

theorem ptr_snd_lt (H : LH s σ q) (b : ℕ) : (ptrOf s σ b).2 < 2 ^ w := by
  unfold ptrOf; split_ifs with h
  · exact Nat.two_pow_pos w
  · have hk := (H.hs.hloc b h).2.1
    simp only
    have h1 := slotOf_lt' (σ := σ) H.hD (s.loc b) ((s.ids (s.loc b)).idxOf b) hk
    have h2 : D * 2 ^ s.loc b ≤ D * 2 ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)
    have := H.hnw; omega

theorem ptr_fst_ne (b k : ℕ) (hk : 1 ≤ k) : (ptrOf s σ b).1 = k ↔ s.loc b = k := by
  unfold ptrOf; split_ifs with h <;> simp only <;> omega

theorem ptr_snd_found (b : ℕ) (h : s.loc b ≠ 0) :
    (ptrOf s σ b).2 = slotOf σ (s.loc b) ((s.ids (s.loc b)).idxOf b) := by
  unfold ptrOf; rw [if_neg h]

theorem Fcur_found (jd m : ℕ) (hm : m < nL s) (h : s.loc (bj D q jd) = (FL K s.t s.top)[m]'hm) :
    Fcur s σ q jd (m + 1) = fdRec s σ (bj D q jd) := by
  have hk := ((mem_FL _ _ _).mp (List.getElem_mem hm)).1
  unfold Fcur; rw [if_pos ⟨by omega, by rw [h, (nodup_FL _ _).idxOf_getElem m hm]; omega⟩]

theorem Fcur_not (jd m : ℕ) (hm : m < nL s) (h : s.loc (bj D q jd) ≠ (FL K s.t s.top)[m]'hm) :
    Fcur s σ q jd (m + 1) = Fcur s σ q jd m := by
  have hne : (FL K s.t s.top).idxOf (s.loc (bj D q jd)) ≠ m := by
    intro he
    apply h
    have hl : (FL K s.t s.top).idxOf (s.loc (bj D q jd)) < (FL K s.t s.top).length := by unfold nL at hm; omega
    have := List.getElem_idxOf hl
    simp only [he] at this
    exact this.symm
  unfold Fcur
  congr 1
  apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem rP_ne_fR (i : ℕ) : fR i ≠ rP := by
  intro h; have := congrArg Fin.val h; rw [fR_val] at this; simp [rP] at this; omega

theorem rA_ne_fR (i : ℕ) : fR i ≠ rA := by
  intro h; have := congrArg Fin.val h; rw [fR_val] at this; simp [rA] at this; omega

theorem mAt_succ_out (init : Bool) (u n a : ℕ) (h : ¬ (slB s σ q n ≤ a ∧ a < slB s σ q n + 72)) :
    mAt s σ q init u (n + 1) a = mAt s σ q init u n a := by
  have e : (∃ i, i < n + 1 ∧ slB s σ q i ≤ a ∧ a < slB s σ q i + 72) ↔
      (∃ i, i < n ∧ slB s σ q i ≤ a ∧ a < slB s σ q i + 72) := by
    constructor
    · rintro ⟨i, hi, hl⟩
      refine ⟨i, ?_, hl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
      · exact h'
      · subst h'; exact absurd hl h
    · rintro ⟨i, hi, hl⟩; exact ⟨i, by omega, hl⟩
  unfold mAt
  simp only [e]

theorem probe_step (H : LH s σ q) (init : Bool) (jd m : ℕ) (hjd : jd < D) (hm : m < nL s) (r : Rg w)
    (hr : RI s σ q jd m r) :
    let k := (FL K s.t s.top)[m]'hm
    let x := exec (probeP D K k (D * age K s.t k + jd)) r (mAt s σ q init jd (jd * nL s + m))
    RI s σ q jd (m + 1) x.1 ∧ x.2.1 = mAt s σ q init jd (jd * nL s + m + 1) ∧
      x.2.2 = pT s (jd * nL s + m) (revS s σ q (jd * nL s + m)) := by
  intro k x
  have hnr := n_lt_r (s := s) jd m hjd hm
  have hkn : kN s (jd * nL s + m) = k := kN_eq jd m hm
  have hjn : Abs.jd s (jd * nL s + m) = jd := jd_eq jd m hm
  have hkl : 1 ≤ k ∧ k ≤ K := by have := kN_le s ⟨_, hnr⟩; simp only [hkn] at this; exact this
  have hb : bj D q jd = pid D q.addr (D - 1 - Abs.jd s (jd * nL s + m)) := by rw [hjn]; rfl
  set n := jd * nL s + m with hn
  set mem := mAt s σ q init jd n with hmem
  set c := D * age K s.t k + jd with hc
  obtain ⟨h0, h1, h2, hA, hS, hF⟩ := hr
  have hAv : (r rA).val = (ptrOf s σ (bj D q jd)).1 := by rw [hA]; exact wN_val (ptr_fst_lt H _)
  have hCiff : (r rA).val = k ↔ s.loc (bj D q jd) = k := by rw [hAv]; exact ptr_fst_ne _ _ hkl.1
  -- the probed slot
  have hrevlt := revS_lt H n hnr
  rw [hkn] at hrevlt
  have hrevw : revS s σ q n < 2 ^ w := by
    have : D * 2 ^ k ≤ D * 2 ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hkl.2)
    have := H.hnw; omega
  set r1 := Function.update r rP (if (r rA).val = k then r rS else mem (dpB D K k + c)) with hr1
  have hr1P : r1 rP = wN w (revS s σ q n) := by
    rw [hr1, Function.update_self]
    by_cases hC : (r rA).val = k
    · rw [if_pos hC, hS]
      have hl := hCiff.mp hC
      congr 1
      rw [ptr_snd_found _ (by omega), hl]
      unfold revS; rw [hkn]; congr 1
      unfold eeN; rw [hkn, ← hb, if_pos hl]
    · rw [if_neg hC, hmem, mAt_dp H init _ _ _ _ hkl.1]
      have hnf : s.loc (pid D q.addr (D - 1 - Abs.jd s n)) ≠ kN s n := by
        rw [hkn, ← hb]; exact fun h => hC (hCiff.mpr h)
      have hee : eeN s q.addr n = (s.ids k).length + c := by
        unfold eeN; rw [if_neg hnf, hkn, hjn, hc]; ring
      have hel := eeN_lt H n hnr
      rw [hee, hkn] at hel
      rw [encM_dp s init σ H.hD k c hkl.1 hkl.2 (by omega), if_pos (by rw [← hkn]; exact kN_full s ⟨n, hnr⟩)]
      unfold dpW; rw [if_pos (by omega)]
      unfold revS; rw [hkn, hee]
  have hr1v : (r1 rP).val = revS s σ q n := by rw [hr1P]; exact wN_val hrevw
  have hslB : lvB D k + 72 * (r1 rP).val = slB s σ q n := by rw [hr1v]; unfold slB; rw [hkn]
  have hr1A : r1 rA = r rA := by rw [hr1, Function.update_of_ne (by decide)]
  -- reads
  have eR := exec_reads (fun r : Rg w => lvB D k + 72 * (r rP).val) (fun r : Rg w => (r rA).val = k) fR
    (fun i r v => by rw [Function.update_of_ne (rP_ne_fR i).symm])
    (fun i r v => by rw [Function.update_of_ne (rA_ne_fR i).symm]) 72 r1 mem
  set r2 := if (r1 rA).val = k then updN fR (fun i => mem (lvB D k + 72 * (r1 rP).val + i)) 72 r1 else r1 with hr2
  have hr2P : r2 rP = r1 rP := by
    rw [hr2]; split_ifs
    · rw [updN_fR _ 72 le_rfl, if_neg (by simp [rP])]
    · rfl
  have hr2o : ∀ j : Fin 1024, j.val < 600 → r2 j = r1 j := by
    intro j hj; rw [hr2]; split_ifs
    · rw [updN_fR _ 72 le_rfl, if_neg (by omega)]
    · rfl
  -- writes
  have eW := exec_writes (fun r : Rg w => lvB D k + 72 * (r rP).val) (fun i (_ : Rg w) => if i = 1 then wN w 3 else z w) 72 r2
  have ex : x = (r2, fun a => if lvB D k + 72 * (r2 rP).val ≤ a ∧ a < lvB D k + 72 * (r2 rP).val + 72 then
      (if a - (lvB D k + 72 * (r2 rP).val) = 1 then wN w 3 else z w) else mem a,
      (false, dpB D K k + c) :: ((List.range 72).map (fun i => (false, lvB D k + 72 * (r1 rP).val + i)) ++
        (List.range 72).map (fun i => (true, lvB D k + 72 * (r2 rP).val + i)))) := by
    simp only [x, probeP, List.singleton_append, exec_append, exec]
    rw [← hr1, eR]
    try rw [← hr2]
    rw [eW]
    rfl
  rw [hr2P, hslB] at ex
  rw [ex]
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hr2o 0 (by decide), hr1, Function.update_of_ne (by decide), h0]
  · rw [hr2o 1 (by decide), hr1, Function.update_of_ne (by decide), h1]
  · rw [hr2o 2 (by decide), hr1, Function.update_of_ne (by decide), h2]
  · rw [hr2o rA (by decide), hr1A, hA]
  · rw [hr2o rS (by decide), hr1, Function.update_of_ne (by decide), hS]
  · by_cases hC : s.loc (bj D q jd) = k
    · rw [Fcur_found jd m hm hC]
      have hC1 : (r1 rA).val = k := by rw [hr1A]; exact hCiff.mpr hC
      rw [hr2, if_pos hC1, Fv_updN, hslB]
      funext i
      rw [hmem, mAt_slot H init _ _ _ _ hnr le_rfl i.2]
      have hloc : s.loc (pid D q.addr (D - 1 - Abs.jd s n)) = kN s n := by rw [← hb, hkn]; exact hC
      rw [encM_found H init n hnr hloc i i.2, ← hb]
      unfold fdRec; rw [if_pos (by omega)]
      congr 1
      rw [ptr_snd_found _ (by omega), hC]
      unfold revS; rw [hkn]; congr 1
      unfold eeN; rw [hkn, ← hb, if_pos hC]
    · rw [Fcur_not jd m hm hC, ← hF]
      have hC1 : ¬ (r1 rA).val = k := by rw [hr1A]; exact fun h => hC (hCiff.mp h)
      rw [hr2, if_neg hC1]
      funext i; unfold Fv; rw [hr1, Function.update_of_ne (rP_ne_fR i)]
  · funext a
    have hge := slB_ge H n hnr
    have hlo := lvB_one (D := D)
    have hRt : Rt = 1 := rfl
    have hUb : Ub = 145 := rfl
    by_cases hin : slB s σ q n ≤ a ∧ a < slB s σ q n + 72
    · rw [if_pos hin]
      unfold mAt
      have hnu : ¬ (Ub ≤ a ∧ a < Ub + 72 * D ∧ D - 1 - (a - Ub) / 72 < jd) := by omega
      have hnr0 : ¬ (a = Rt + 1 ∨ a = Rt + 2) := by omega
      have hex : ∃ i, i < n + 1 ∧ slB s σ q i ≤ a ∧ a < slB s σ q i + 72 := ⟨n, by omega, hin⟩
      rw [if_neg hnr0, if_neg hnu, if_pos hex]
      obtain ⟨t, rfl⟩ : ∃ t, a = slB s σ q n + t := ⟨a - slB s σ q n, by omega⟩
      have e1 : slB s σ q n = Ub + 72 * (D * (2 ^ kN s n - 1) + revS s σ q n) := by
        have := lvB_sub (D := D) (kN s n) (revS s σ q n) 0; unfold slB; omega
      have e2 : slB s σ q n + t - Ub = t + 72 * (D * (2 ^ kN s n - 1) + revS s σ q n) := by omega
      rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
    · rw [if_neg hin, hmem, mAt_succ_out init _ _ _ hin]
  · unfold pT slB; rw [hkn, hjn]
theorem enc0_val (H : LH s σ q) : ((q.encode 0).val = 1) ↔ q.isWrite = true := by
  have hw := H.hw
  simp only [Req.encode, Matrix.cons_val_zero, Word.ofNat]
  cases q.isWrite <;> simp [Nat.mod_eq_of_lt hw]

theorem enc1_val (H : LH s σ q) : (q.encode 1).val = (q.addr : ℕ) := by
  have := H.hNw; have := q.addr.2
  simp only [Req.encode, Matrix.cons_val_one, Word.ofNat]
  simp [Nat.mod_eq_of_lt (show (q.addr : ℕ) < 2 ^ w by omega)]

theorem enc2 : q.encode 2 = q.data := by simp [Req.encode]

theorem Fcur_full (H : LH s σ q) (jd : ℕ) : Fcur s σ q jd (nL s) = fdRec s σ (bj D q jd) := by
  unfold Fcur
  split_ifs with h
  · rfl
  · unfold fdRec
    by_cases h0 : s.loc (bj D q jd) ≠ 0
    · exfalso; apply h; refine ⟨h0, ?_⟩
      obtain ⟨_, hk, hf⟩ := H.hs.hloc _ h0
      have hmem : s.loc (bj D q jd) ∈ FL K s.t s.top := (mem_FL _ _ _).mpr ⟨by omega, hk, hf⟩
      unfold nL; exact List.idxOf_lt_length_iff.mpr hmem
    · rw [if_neg h0]

theorem fd_ptr (H : LH s σ q) (b bit : ℕ) (hb : 2 ≤ b) (hbit : bit < 2) :
    fdRec s σ b ⟨3 + 2 * bit, by show 3 + 2 * bit < 72; omega⟩ = wN w (ptrOf s σ (2 * b + bit)).1 ∧
      fdRec s σ b ⟨4 + 2 * bit, by show 4 + 2 * bit < 72; omega⟩ = wN w (ptrOf s σ (2 * b + bit)).2 := by
  unfold fdRec
  split_ifs with h
  · interval_cases bit <;> simp [liveRec]
  · have h0 : s.loc (2 * b + bit) = 0 := by
      by_contra hc
      have := (H.hs.hclos _ hc (by omega)).1
      rw [show (2 * b + bit) / 2 = b by omega] at this
      exact h this
    have hp : ptrOf s σ (2 * b + bit) = (0, 0) := by unfold ptrOf; rw [if_pos h0]
    rw [hp]
    simp only [frRec, wN_zero]
    constructor <;> (split_ifs <;> first | rfl | omega)

theorem mAt_unit_succ (init : Bool) (jd n a : ℕ) (hjd : jd < D)
    (ha : ¬ (Ub + 72 * (D - 1 - jd) ≤ a ∧ a < Ub + 72 * (D - 1 - jd) + 72)) :
    mAt s σ q init (jd + 1) n a = mAt s σ q init jd n a := by
  have e : (Ub ≤ a ∧ a < Ub + 72 * D ∧ D - 1 - (a - Ub) / 72 < jd + 1) ↔
      (Ub ≤ a ∧ a < Ub + 72 * D ∧ D - 1 - (a - Ub) / 72 < jd) := by
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩ <;> omega
  unfold mAt
  simp only [e]

theorem unit_step (H : LH s σ q) (init : Bool) (jd : ℕ) (hjd : jd < D) (r : Rg w)
    (hr : RI s σ q jd (nL s) r) :
    let x := exec (unitP D (D - 1 - jd)) r (mAt s σ q init jd (jd * nL s + nL s))
    x.2.1 = mAt s σ q init (jd + 1) (jd * nL s + nL s) ∧ x.2.2 = uT D jd ∧
      (jd + 1 < D → RI s σ q (jd + 1) 0 x.1) ∧
      (jd + 1 = D → x.1 rAns = fdRec s σ (pid D q.addr 0) ⟨8 + (q.addr : ℕ) % 64, by show 8 + (q.addr : ℕ) % 64 < 72; omega⟩) := by
  intro x
  obtain ⟨h0, h1, h2, hA, hS, hF⟩ := hr
  rw [Fcur_full H] at hF
  set d := D - 1 - jd with hd
  set mem := mAt s σ q init jd (jd * nL s + nL s) with hmem
  have hbj : bj D q jd = pid D q.addr d := rfl
  have hval : ∀ i, i < 72 → valU d i r = uRec s σ q d i := by
    intro i hi
    unfold valU uRec addrOf
    simp only [h0, h1, h2, enc1_val H, enc0_val H, enc2]
    split_ifs <;> try rfl
    have : r (fR i) = Fv r ⟨i, hi⟩ := by unfold Fv; rfl
    rw [this, hF, hbj]
    exact congrArg _ (Fin.ext (Nat.mod_eq_of_lt hi).symm)
  have eL : unitP (w := w) D d = (List.range 71).map (fun i => Ins.wr (fun _ => Ub + 72 * d + i) (valU d i) id) ++
      [Ins.wr (fun _ => Ub + 72 * d + 71) (valU d 71) (endDepth D d)] := by
    unfold unitP
    rw [List.range_succ, List.map_append]
    congr 1 <;> try (apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; rw [if_neg (by omega)])
  have eW := exec_writes (fun _ : Rg w => Ub + 72 * d) (fun i => valU d i) 71 r mem
  have ex : x = (endDepth D d r, Function.update (fun a => if Ub + 72 * d ≤ a ∧ a < Ub + 72 * d + 71 then
      valU d (a - (Ub + 72 * d)) r else mem a) (Ub + 72 * d + 71) (valU d 71 r),
      (List.range 71).map (fun i => (true, Ub + 72 * d + i)) ++ [(true, Ub + 72 * d + 71)]) := by
    simp only [x]
    rw [← hd, ← hmem, eL, exec_append, eW]
    rfl
  rw [ex]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext a
    have hUb : Ub = 145 := rfl
    by_cases hin : Ub + 72 * d ≤ a ∧ a < Ub + 72 * d + 72
    · have hv : (Function.update (fun a => if Ub + 72 * d ≤ a ∧ a < Ub + 72 * d + 71 then
          valU d (a - (Ub + 72 * d)) r else mem a) (Ub + 72 * d + 71) (valU d 71 r)) a =
          valU d (a - (Ub + 72 * d)) r := by
        rw [Function.update_apply]
        split_ifs with h3 h4
        · rw [h3, Nat.add_sub_cancel_left]
        · rfl
        · omega
      rw [hv, hval _ (by omega)]
      unfold mAt
      have hnr0 : ¬ (a = Rt + 1 ∨ a = Rt + 2) := by unfold Rt; omega
      have hu : Ub ≤ a ∧ a < Ub + 72 * D ∧ D - 1 - (a - Ub) / 72 < jd + 1 := by
        refine ⟨by omega, by omega, ?_⟩
        have : (a - Ub) / 72 = d := by omega
        omega
      rw [if_neg hnr0, if_pos hu]
      have e1 : (a - Ub) / 72 = d := by omega
      have e2 : (a - Ub) % 72 = a - (Ub + 72 * d) := by omega
      rw [e1, e2]
    · rw [Function.update_of_ne (by omega), if_neg (by omega), mAt_unit_succ init jd _ a hjd hin]
  · unfold uT; rw [List.range_succ, List.map_append]; rfl
  · intro hlt
    have hd1 : d ≠ 0 := by omega
    unfold endDepth; rw [if_neg hd1]
    unfold nextBlk setPtr addrOf
    rw [h1, enc1_val H]
    have hpb := pid_succ (D := D) (q.addr : ℕ) (d - 1)
    rw [show d - 1 + 1 = d by omega] at hpb
    have hb2 : 2 ≤ pid D q.addr d := by
      have := pid_bounds (D := D) q.addr d H.ha (by omega)
      have : 2 ≤ 2 ^ (D - d) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (D - d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    set c := pid D q.addr (d - 1) with hc
    have hc2 : c = 2 * pid D q.addr d + c % 2 := by omega
    have hbj' : bj D q (jd + 1) = c := by unfold bj; rw [hc]; congr 1 <;> omega
    obtain ⟨p1, p2⟩ := fd_ptr H (pid D q.addr d) (c % 2) hb2 (Nat.mod_lt _ (by norm_num))
    rw [← hc2] at p1 p2
    have hFr : ∀ i (hi : i < 72), r (fR i) = fdRec s σ (pid D q.addr d) ⟨i, hi⟩ := by
      intro i hi; have : r (fR i) = Fv r ⟨i, hi⟩ := by unfold Fv; rfl
      rw [this, hF, hbj]
    have nf : ∀ (j : Fin 1024), j.val < 600 → ∀ (b : ℕ) (r' : Rg w), fresh b r' j = r' j := by
      intro j hj b r'; unfold fresh; rw [if_neg (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [nf 0 (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), h0]
    · rw [nf 1 (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), h1]
    · rw [nf 2 (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), h2]
    · rw [nf rA (by decide), Function.update_of_ne (by decide), Function.update_self, hbj', hFr _ (by omega), ← p1]
    · rw [nf rS (by decide), Function.update_self, hbj', hFr _ (by omega), ← p2]
    · funext i
      have hi := i.2
      unfold Fv Fcur
      rw [if_neg (by omega), hbj']
      unfold fresh frRec
      rw [if_pos (by rw [fR_val]; omega)]
      simp only [fR_val, Nat.mod_eq_of_lt (show i.val < 72 from hi)]
      split_ifs <;> first | rfl | omega
  · intro heq
    have hd0 : d = 0 := by omega
    unfold endDepth; rw [if_pos hd0, Function.update_self]
    unfold addrOf; rw [h1, enc1_val H]
    have : r (fR (8 + (q.addr : ℕ) % 64)) = Fv r ⟨8 + (q.addr : ℕ) % 64, by show 8 + (q.addr : ℕ) % 64 < 72; omega⟩ := by unfold Fv; rfl
    rw [this, hF, hbj, hd0]

theorem root_ptr (H : LH s σ q) (init : Bool) (hinit : init = false → s = s0 w N D K) (bit : ℕ) (hbit : bit < 2) :
    (if init then rootRec s σ ⟨3 + 2 * bit, by show 3 + 2 * bit < 72; omega⟩ else z w) = wN w (ptrOf s σ (2 + bit)).1 ∧
    (if init then rootRec s σ ⟨4 + 2 * bit, by show 4 + 2 * bit < 72; omega⟩ else z w) = wN w (ptrOf s σ (2 + bit)).2 := by
  cases init with
  | true => interval_cases bit <;> simp [rootRec]
  | false =>
    have hs := hinit rfl
    subst hs
    have : ptrOf (s0 w N D K) σ (2 + bit) = (0, 0) := by unfold ptrOf; simp [s0]
    rw [this]; simp [wN_zero]

theorem mAt_zero (init : Bool) :
    mAt s σ q init 0 0 = Function.update (Function.update (encM s init σ) (Rt + 1) (wN w 1)) (Rt + 2) (wN w 1) := by
  funext a
  unfold mAt
  simp only [Function.update_apply, Nat.not_lt_zero, and_false, false_and, exists_false, if_false]
  by_cases h1 : a = Rt + 2
  · simp [h1]
  · by_cases h2 : a = Rt + 1
    · simp [h2, Rt]
    · simp [h1, h2]

theorem root_step (H : LH s σ q) (init : Bool) (hinit : init = false → s = s0 w N D K) (r : Rg w)
    (h0 : r 0 = q.encode 0) (h1 : r 1 = q.encode 1) (h2 : r 2 = q.encode 2) :
    let x := exec (rootP (w := w) D) r (encM s init σ)
    RI s σ q 0 0 x.1 ∧ x.2.1 = mAt s σ q init 0 0 ∧ x.2.2 = rootT := by
  intro x
  have eL : (List.range 72).map (fun i => Ins.rd (fun _ => Rt + i) (fun r v => Function.update r (fR i) v)) =
      (List.range 72).map (fun i => Ins.rd (fun r : Rg w => (fun _ => Rt) r + i)
        (fun r v => if (fun _ : Rg w => True) r then Function.update r (fR i) v else r)) := by
    apply List.map_congr_left; intro i _; simp
  have eR := exec_reads (fun _ : Rg w => Rt) (fun _ : Rg w => True) fR (fun _ _ _ => rfl) (fun _ _ _ => Iff.rfl) 72 r
    (encM s init σ)
  set r1 := updN fR (fun i => encM s init σ (Rt + i)) 72 r with hr1
  have ex : x = (nextBlk D D r1, Function.update (Function.update (encM s init σ) (Rt + 1) (wN w 1)) (Rt + 2) (wN w 1),
      rootT) := by
    simp only [x, rootP, exec_append, eL]
    rw [eR]
    simp only [if_true, exec, id, rootT]
  rw [ex, mAt_zero]
  dsimp only
  have hr1o : ∀ j : Fin 1024, j.val < 600 → r1 j = r j := by
    intro j hj; rw [hr1, updN_fR _ 72 le_rfl, if_neg (by omega)]
  have hr1F : ∀ i (hi : i < 72), r1 (fR i) = if init then rootRec s σ ⟨i, hi⟩ else z w := by
    intro i hi; rw [hr1, updN_fR _ 72 le_rfl, if_pos (by rw [fR_val]; omega)]
    simp only [fR_val, Nat.mod_eq_of_lt hi, Nat.add_sub_cancel_left]
    exact encM_root s init σ i hi
  have hb := pid_bounds (D := D) q.addr (D - 1) H.ha (by omega)
  rw [show D - (D - 1) = 1 by have := H.hD; omega] at hb
  norm_num at hb
  set b := pid D q.addr (D - 1) with hbdef
  have hb2 : b = 2 + b % 2 := by omega
  obtain ⟨p1, p2⟩ := root_ptr H init hinit (b % 2) (Nat.mod_lt _ (by norm_num))
  rw [← hb2] at p1 p2
  have hbj : bj D q 0 = b := by unfold bj; rw [hbdef]; congr 1
  have nf : ∀ (j : Fin 1024), j.val < 600 → ∀ (c : ℕ) (r' : Rg w), fresh c r' j = r' j := by
    intro j hj c r'; unfold fresh; rw [if_neg (by omega)]
  have ha1 : addrOf r1 = q.addr := by unfold addrOf; rw [hr1o 1 (by decide), h1, enc1_val H]
  unfold nextBlk setPtr
  rw [ha1, show D - 1 = D - 1 from rfl, ← hbdef]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rw [nf 0 (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr1o 0 (by decide), h0]
  · rw [nf 1 (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr1o 1 (by decide), h1]
  · rw [nf 2 (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide), hr1o 2 (by decide), h2]
  · rw [nf rA (by decide), Function.update_of_ne (by decide), Function.update_self, hbj, hr1F _ (by omega), ← p1]
  · rw [nf rS (by decide), Function.update_self, hbj, hr1F _ (by omega), ← p2]
  · funext i
    have hi := i.2
    unfold Fv Fcur
    rw [if_neg (by omega), hbj]
    unfold fresh frRec
    rw [if_pos (by rw [fR_val]; omega)]
    simp only [fR_val, Nat.mod_eq_of_lt (show i.val < 72 from hi)]
    split_ifs <;> first | rfl | omega

theorem ans_eq (H : LH s σ q) :
    fdRec s σ (pid D q.addr 0) ⟨8 + (q.addr : ℕ) % 64, by show 8 + (q.addr : ℕ) % 64 < 72; omega⟩ = s.dat q.addr := by
  have hl : pid D q.addr 0 = 2 ^ D + (q.addr : ℕ) / 64 := by simp [pid, leaf]
  unfold fdRec
  split_ifs with h
  · simp only [liveRec]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [Nat.add_sub_cancel_left]
    unfold datW
    have e : 64 * (pid D q.addr 0 - 2 ^ D) + (q.addr : ℕ) % 64 = q.addr := by rw [hl]; omega
    rw [dif_pos ⟨by omega, by rw [e]; exact q.addr.2⟩]
    congr 1; exact Fin.ext e
  · simp only [frRec]
    rw [if_neg (by omega), if_neg (by omega)]
    by_contra hc
    exact h (by rw [← leaf_eq_pid]; exact H.hdI q.addr (Ne.symm hc))

/-- Registers the lookup program never writes. -/
def Wk (i : Fin 1024) : Prop := i.val < 520 ∨ (524 ≤ i.val ∧ i.val < 600) ∨ 672 ≤ i.val

theorem wk_upd {i j : Fin 1024} (hi : Wk i) (hj : ¬ Wk j) (r : Rg w) (v : Word w) : Function.update r j v i = r i :=
  Function.update_of_ne (fun h => hj (by rw [← h]; exact hi)) _ _

theorem wk_fR (i : ℕ) : ¬ Wk (fR i) := by unfold Wk; rw [fR_val]; omega

theorem wk_fresh {i : Fin 1024} (hi : Wk i) (b : ℕ) (r : Rg w) : fresh b r i = r i := by
  unfold fresh; rw [if_neg (by unfold Wk at hi; omega)]

theorem wk_nextBlk {i : Fin 1024} (hi : Wk i) (d : ℕ) (r : Rg w) : nextBlk D d r i = r i := by
  unfold nextBlk setPtr
  rw [wk_fresh hi, wk_upd hi (by unfold Wk; decide), wk_upd hi (by unfold Wk; decide)]

theorem keeps_prog (t : ℕ) (top : Bool) : ∀ x ∈ prog (w := w) D K t top, Keeps Wk x := by
  intro x hx
  simp only [prog, rootP, probeP, unitP, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.mem_range, List.not_mem_nil, or_false, List.singleton_append] at hx
  rcases hx with (⟨i, -, rfl⟩ | rfl | rfl) | ⟨jd, -, (⟨k, -, (rfl | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩⟩ | ⟨i, -, rfl⟩)⟩
  · intro r v j hj; exact wk_upd hj (wk_fR i) r v
  · intro r j hj; rfl
  · intro r j hj; exact wk_nextBlk hj D r
  · intro r v j hj; exact wk_upd hj (by unfold Wk; decide) r _
  · intro r v j hj; try dsimp only
    split_ifs
    · exact wk_upd hj (wk_fR i) r v
    · rfl
  · intro r j hj; rfl
  · intro r j hj; try dsimp only
    split_ifs
    · unfold endDepth; split_ifs
      · exact wk_upd hj (by unfold Wk; decide) r _
      · exact wk_nextBlk hj _ r
    · rfl

theorem look_exec (H : LH s σ q) (init : Bool) (hinit : init = false → s = s0 w N D K) (r : Rg w)
    (h0 : r 0 = q.encode 0) (h1 : r 1 = q.encode 1) (h2 : r 2 = q.encode 2) :
    let x := exec (prog (w := w) D K s.t s.top) r (encM s init σ)
    x.2.1 = mAt s σ q init D (D * nL s) ∧ x.2.2 = trL s (revS s σ q) ∧ x.1 rAns = s.dat q.addr ∧
      ∀ i, Wk i → x.1 i = r i := by
  intro x
  have hD := H.hD
  refine ⟨?_, ?_, ?_, fun i hi => exec_keeps Wk _ (keeps_prog (D := D) (K := K) s.t s.top) r _ i hi⟩
  all_goals
    obtain ⟨hR1, hR2, hR3⟩ := root_step (σ := σ) H init hinit r h0 h1 h2
    have outer := exec_flatMap (fun jd => (FL K s.t s.top).flatMap (fun k => probeP D K k (D * age K s.t k + jd)) ++
        unitP (w := w) D (D - 1 - jd))
      (fun jd r' m' => m' = mAt s σ q init jd (jd * nL s) ∧ (jd < D → RI s σ q jd 0 r') ∧
        (jd = D → r' rAns = s.dat q.addr))
      (fun jd => (List.range' (jd * nL s) (nL s)).flatMap (fun n => pT s n (revS s σ q n)) ++ uT D jd)
      (List.range D) 0 (exec (rootP (w := w) D) r (encM s init σ)).1 (exec (rootP (w := w) D) r (encM s init σ)).2.1
      ⟨by rw [hR2]; simp, fun _ => hR1, fun h => by omega⟩ (by
        intro jd hjd r' m' hI
        simp only [List.length_range] at hjd
        simp only [List.getElem_range, Nat.zero_add] at hI ⊢
        obtain ⟨hm, hri, -⟩ := hI
        have inner := exec_flatMap (fun k => probeP (w := w) D K k (D * age K s.t k + jd))
          (fun n r'' m'' => RI s σ q jd (n - jd * nL s) r'' ∧ m'' = mAt s σ q init jd n)
          (fun n => pT s n (revS s σ q n)) (FL K s.t s.top) (jd * nL s) r' m'
          ⟨by simpa using hri hjd, hm⟩ (by
            intro i hi r'' m'' hI
            obtain ⟨hr, hm''⟩ := hI
            rw [show jd * nL s + i - jd * nL s = i by omega] at hr
            obtain ⟨a1, a2, a3⟩ := probe_step H init jd i hjd hi r'' hr
            subst hm''
            refine ⟨⟨by rw [show jd * nL s + i + 1 - jd * nL s = i + 1 by omega]; exact a1, a2⟩, a3⟩)
        obtain ⟨⟨hr2, hm2⟩, ht2⟩ := inner
        rw [show jd * nL s + (FL K s.t s.top).length - jd * nL s = nL s by unfold nL; omega] at hr2
        rw [show (FL K s.t s.top).length = nL s from rfl] at hm2
        rw [exec_append, hm2]
        dsimp only
        obtain ⟨b1, b2, b3, b4⟩ := unit_step H init jd hjd _ hr2
        refine ⟨⟨?_, b3, fun h => by rw [b4 h]; exact ans_eq H⟩, ?_⟩
        · rw [show (jd + 1) * nL s = jd * nL s + nL s by ring]; exact b1
        · rw [b2, ht2]; rfl)
    simp only [Nat.zero_add, List.length_range] at outer
    obtain ⟨⟨o1, -, o3⟩, o4⟩ := outer
  · simp only [x, prog, exec_append]; rw [o1]
  · simp only [x, prog, exec_append]; rw [o4, hR3]; rfl
  · simp only [x, prog, exec_append]; exact o3 (by trivial)

theorem res_wk (i : Fin 1024) (h : Res i) : Wk i := by
  unfold Res at h; unfold Wk
  rcases h with h | h | h | h | h <;> subst h <;> decide

theorem keeps_mono {P Q : Fin 1024 → Prop} (hPQ : ∀ i, Q i → P i) (x : Ins w 1021) (h : Keeps P x) : Keeps Q x := by
  cases x with
  | rd a u => intro r v i hi; exact h r v i (hPQ i hi)
  | wr a v u => intro r i hi; exact h r i (hPQ i hi)

theorem exec_sP_prog (t : ℕ) (top : Bool) (r : Rg w) (m : Mem w) :
    exec (sP Res (prog (w := w) D K t top)) (strip Res r) m = exec (prog D K t top) (strip Res r) m :=
  exec_sP Res _ (fun x hx => keeps_mono res_wk x (keeps_prog t top x hx)) _ _ (strip_strip Res r)

theorem strip_setIn (R : Rg w) (x : Fin 3 → Word w) (i : Fin 3) :
    strip Res (setIn R x) ⟨i.val, by omega⟩ = x i := by
  have hi := i.2
  unfold strip setIn
  rw [if_neg (by unfold Res phR tR topR pcR initR; intro h; rcases h with h | h | h | h | h <;>
      (have := congrArg Fin.val h; simp at this; omega))]
  simp

end lemmas

end PerfORAM.Look

end


-- ===== Solutions.PerfORAM.RunEq =====
section

set_option autoImplicit false

/-! # PerfORAM.RunEq — U3d: the run of one access

The machine `M hC D K` started on the encoding of `(s, σ)` with a request runs the wrapped lookup
program (`look_exec`), skips into phase 1, runs the rebuild circuit `rbc j` (`EmbedR.circuit_run`),
skips to `fin` and halts. With the rebuild law (`rb_exists`) the result is
`(unif Perm).map (π ↦ some (encR …, outF (RLj j) mA π, trL ++ circTrace (rbc j)))`. -/

namespace PerfORAM.Prog

open OblivRAM OblivRAMLib

variable {w K : ℕ}

section wrap
variable (Res : Fin (K + 3) → Prop) [DecidablePred Res] (pcR : Fin (K + 3)) [Fact (Res pcR)]

/-- `runs_wrap` with an invariant that only needs to survive the program's own updates. -/
theorem runs_wrap2 (M : Machine w K) (p : List (Ins w K)) (G : Regs w K → Prop) (P : Fin (K + 3) → Prop)
    (hP : ∀ x ∈ p, Keeps P x)
    (hG : ∀ x r c, G r → (∀ i, P i → x i = strip Res r i) → G (withRes Res pcR x r c))
    (hM : ∀ r, G r → ∀ (h : pcOf pcR r < p.length), M.step r = opOf (wrapI Res pcR (p[pcOf pcR r]'h)) r) :
    ∀ n (r : Regs w K), pcOf pcR r + n = p.length → p.length < 2 ^ w → G r →
      Runs M ((wrapP Res pcR p).drop (pcOf pcR r)) r := by
  intro n
  induction n with
  | zero =>
    intro r hn _ _
    have : (wrapP Res pcR p).drop (pcOf pcR r) = [] := by simp [wrapP, ← hn]
    rw [this]; trivial
  | succ n ih =>
    intro r hn hlt hGr
    have hi : pcOf pcR r < p.length := by omega
    have hd : (wrapP Res pcR p).drop (pcOf pcR r) =
        wrapI Res pcR (p[pcOf pcR r]'hi) :: (wrapP Res pcR p).drop (pcOf pcR r + 1) := by
      unfold wrapP
      rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_map]
    rw [hd]
    have hs := hM r hGr hi
    have hmem := hP _ (List.getElem_mem hi)
    generalize p[pcOf pcR r]'hi = ins at hs hmem
    cases ins with
    | rd a u =>
      refine ⟨hs, fun v => ?_⟩
      have := ih (withRes Res pcR (u (strip Res r) v) r (pcOf pcR r + 1))
        (by rw [pcOf_withRes _ _ _ _ _ (by omega)]; omega) hlt
        (hG _ _ _ hGr (fun i hi => hmem _ _ i hi))
      rwa [pcOf_withRes _ _ _ _ _ (by omega)] at this
    | wr a v u =>
      refine ⟨hs, ?_⟩
      have := ih (withRes Res pcR (u (strip Res r)) r (pcOf pcR r + 1))
        (by rw [pcOf_withRes _ _ _ _ _ (by omega)]; omega) hlt
        (hG _ _ _ hGr (fun i hi => hmem _ i hi))
      rwa [pcOf_withRes _ _ _ _ _ (by omega)] at this

end wrap

end PerfORAM.Prog

namespace PerfORAM.Run

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt EmbedR

variable {w N D K : ℕ}

section steps
variable (hC : PerfORAM.CompactStmt) (D K : ℕ)

theorem step_halt (r : Mach.Rg w) (h : (r 1).val = 2 ^ w - 1) : step hC D K r = .halt := by
  unfold step; rw [if_pos h]

theorem step_ph0 (r : Mach.Rg w) (t : ℕ) (top : Bool) (h1 : (r 1).val ≠ 2 ^ w - 1) (h0 : (r phR).val = 0)
    (ht : tOf r = t) (htop : topOf r = top) (h : pcOf pcR r < (prog (w := w) D K t top).length) :
    step hC D K r = opOf (wrapI Res pcR ((prog D K t top)[pcOf pcR r]'h)) r := by
  unfold step; rw [if_neg h1, if_pos h0]
  subst ht htop
  rw [dif_pos h]

theorem step_ph0_end (r : Mach.Rg w) (t : ℕ) (top : Bool) (h1 : (r 1).val ≠ 2 ^ w - 1) (h0 : (r phR).val = 0)
    (ht : tOf r = t) (htop : topOf r = top) (h : pcOf pcR r = (prog (w := w) D K t top).length) :
    step hC D K r = .sample 1 Nat.one_pos fun _ => withRes Res pcR r (toRb r) 0 := by
  unfold step; rw [if_neg h1, if_pos h0]
  subst ht htop
  rw [dif_neg (by omega)]

theorem step_ph1 (r : Mach.Rg w) (j : ℕ) (h1 : (r 1).val ≠ 2 ^ w - 1) (h0 : (r phR).val = 1)
    (hj : jOf K (tOf r) = j) (h : idx r < (rbc (w := w) hC D K j).length) :
    step hC D K r = embedStep (rbc hC D K j) r := by
  unfold step; rw [if_neg h1, if_neg (by omega), if_pos h0, hj, if_pos h]

theorem step_ph1_end (r : Mach.Rg w) (j : ℕ) (h1 : (r 1).val ≠ 2 ^ w - 1) (h0 : (r phR).val = 1)
    (hj : jOf K (tOf r) = j) (h : idx r = (rbc (w := w) hC D K j).length) :
    step hC D K r = .sample 1 Nat.one_pos fun _ => fin K r := by
  unfold step; rw [if_neg h1, if_neg (by omega), if_pos h0, hj, if_neg (by omega)]

end steps

theorem rbc_spec (hC : PerfORAM.CompactStmt) (j : ℕ) (h : RbCond (w := w) D K j) :
    (rbc (w := w) hC D K j).MaxArity 512 ∧ (rbc (w := w) hC D K j).MaxSample (2 ^ w) ∧
      OblivCircuit.Circuit.cost (rbc (w := w) hC D K j) ≤
        2 ^ 1010 * (((RLj D K j).nW + 1) * (Nat.clog 2 (RLj D K j).nW + 1)) + ((RLj D K j).DPhi - (RLj D K j).DPlo) ∧
      (rbc (w := w) hC D K j).length ≤ OblivCircuit.Circuit.cost (rbc (w := w) hC D K j) ∧
      (∀ g ∈ rbc (w := w) hC D K j, ∀ i, g.addr i = 0 ∨ inReg (RLj D K j) (g.addr i) ∨
        (Qb D K ≤ g.addr i ∧ g.addr i < Qb D K + 2 ^ 1000 * sR * (RLj D K j).nL)) ∧
      ∀ (mem : ℕ → Word w) (IDB : ℕ), RbIn (RLj D K j) mem IDB → mem 0 = Word.zero w →
        (∀ a, Qb D K ≤ a → a < Qb D K + 2 ^ 1000 * sR * (RLj D K j).nL → mem a = Word.zero w) →
        RunD (rbc (w := w) hC D K j) mem =
          (PMF.uniformOfFintype (Equiv.Perm (Fin (RLj D K j).nL))).map (outF (RLj D K j) mem) := by
  unfold rbc
  rw [dif_pos h]
  obtain ⟨h1, h2, h3, h4, h5⟩ := Classical.choose_spec
    (rb_exists (w := w) hC (RLj D K j) h.1 h.2.1 0 (Qb D K) h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  refine ⟨fun g hg => h1 g (mem_prune hg), fun g hg => h2 g (mem_prune hg), by rw [prune_cost]; exact h3,
    by rw [prune_cost]; exact prune_length _, fun g hg => h4 g (mem_prune hg), ?_⟩
  intro mem IDB hin hz hq
  rw [RunD_prune]; exact h5 mem IDB hin hz hq

/-! ### Register facts -/

theorem encR_ge3 (t : ℕ) (top init : Bool) (ans : Word w) (i : Fin 1024) (h3 : 3 ≤ i.val)
    (ht : i ≠ tR) (htop : i ≠ topR) (hi : i ≠ initR) : encR t top init ans i = z w := by
  unfold encR; rw [if_neg (by omega), if_neg (by omega), if_neg ht, if_neg htop, if_neg hi]

theorem res_iff (i : Fin 1024) : Res i ↔ 515 ≤ i.val ∧ i.val < 520 := by
  unfold Res phR tR topR pcR initR
  constructor
  · rintro (h | h | h | h | h) <;> subst h <;> simp
  · intro h
    have : i.val = 515 ∨ i.val = 516 ∨ i.val = 517 ∨ i.val = 518 ∨ i.val = 519 := by omega
    rcases this with h | h | h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; left; exact Fin.ext h
    · right; right; right; left; exact Fin.ext h
    · right; right; right; right; exact Fin.ext h

theorem kept_of (i : Fin 1024) (h : i.val < 3 ∨ (515 ≤ i.val ∧ i.val < 1020)) : KeptR i := by
  unfold KeptR Scratch iR iJ iG iGh
  refine ⟨?_, ?_, ?_⟩
  · rintro (h' | h' | h')
    · omega
    · subst h'; simp at h
    · subst h'; simp at h
  · intro h'; subst h'; simp at h
  · intro h'; subst h'; simp at h

theorem scratch_lt (i : Fin 1024) (h : Scratch i) : (3 ≤ i.val ∧ i.val < 515) ∨ i.val = 1020 ∨ i.val = 1022 := by
  unfold Scratch iR iJ at h
  rcases h with h | h | h
  · left; exact h
  · right; left; subst h; rfl
  · right; right; subst h; rfl

/-! ### The run equation -/

set_option maxHeartbeats 1000000 in
theorem run_access (hC : PerfORAM.CompactStmt) {s : St w N D K} {σ : Hid (nn D K)} {q : Req w N}
    (H : LH s σ q) (init : Bool) (hinit : init = false → s = s0 w N D K) (ans : Word w) (O : Oracle w)
    (fuel : ℕ) (hw : 11 ≤ w) (ht : s.t < 2 ^ w)
    (hRb : RbCond (w := w) D K (jOf K s.t))
    (hIn : RbIn (RLj D K (jOf K s.t)) (mAt s σ q init D (D * nL s)) (IDB D))
    (hZ : mAt s σ q init D (D * nL s) 0 = Word.zero w)
    (hQ0 : ∀ a, Qb D K ≤ a → a < Qb D K + 2 ^ 1000 * sR * (RLj D K (jOf K s.t)).nL →
      mAt s σ q init D (D * nL s) a = Word.zero w)
    (hplen : (prog (w := w) D K s.t s.top).length < 2 ^ w)
    (hclen : (rbc (w := w) hC D K (jOf K s.t)).length < 2 ^ w * 2 ^ w)
    (hfuel : (prog (w := w) D K s.t s.top).length + 1 +
      (2 * OblivCircuit.Circuit.cost (rbc (w := w) hC D K (jOf K s.t)) + 2 * (rbc (w := w) hC D K (jOf K s.t)).length) + 2
        ≤ fuel) :
    (M hC D K).run O fuel (setIn (encR s.t s.top init ans) q.encode) (encM s init σ) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin (RLj D K (jOf K s.t)).nL))).map fun π =>
        some (encR (tNext K s.t) (topNext K s.t s.top) true (s.dat q.addr),
          outF (RLj D K (jOf K s.t)) (mAt s σ q init D (D * nL s)) π,
          trL s (revS s σ q) ++ circTrace (rbc (w := w) hC D K (jOf K s.t))) := by
  set p := prog (w := w) D K s.t s.top with hp
  set j := jOf K s.t with hj
  set c := rbc (w := w) hC D K j with hc
  set mA := mAt s σ q init D (D * nL s) with hmA
  set r0 := setIn (encR (w := w) s.t s.top init ans) q.encode with hr0
  have hw2 : 2 ^ 11 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hNw := H.hNw
  have ha := q.addr.2
  -- basic register values
  have r0_hi : ∀ i : Fin 1024, 3 ≤ i.val → r0 i = encR s.t s.top init ans i := by
    intro i hi; rw [hr0]; unfold setIn; rw [dif_neg (by omega)]
  have r0_lo : ∀ i : Fin 3, r0 ⟨i.val, by omega⟩ = q.encode i := by
    intro i; rw [hr0]; unfold setIn; rw [dif_pos i.2]
  have hr0t : r0 tR = wN w s.t := by rw [r0_hi tR (by decide)]; rfl
  have hr0top : r0 topR = wN w (if s.top then 1 else 0) := by rw [r0_hi topR (by decide)]; rfl
  have hr0ph : r0 phR = z w := by rw [r0_hi phR (by decide)]; rfl
  have hr0pc : r0 pcR = z w := by rw [r0_hi pcR (by decide)]; rfl
  have hval1 : (q.encode 1).val ≠ 2 ^ w - 1 := by rw [enc1_val H]; omega
  have htOf : ∀ r : Mach.Rg w, r tR = r0 tR → tOf r = s.t := by
    intro r h; unfold tOf; rw [h, hr0t]; exact wN_val ht
  have htopOf : ∀ r : Mach.Rg w, r topR = r0 topR → topOf r = s.top := by
    intro r h; unfold topOf; rw [h, hr0top]
    cases s.top <;> simp [wN_val (show (1 : ℕ) < 2 ^ w by omega), wN_val (show (0 : ℕ) < 2 ^ w by omega)]
  -- phase A: the lookup program
  have hpc0 : pcOf pcR r0 = 0 := by unfold pcOf; rw [hr0pc]; rfl
  have hruns : Runs (M hC D K) (wrapP Res pcR p) r0 := by
    have := runs_wrap2 Res pcR (M hC D K) p
      (fun r => (r 1).val ≠ 2 ^ w - 1 ∧ (r phR).val = 0 ∧ r tR = r0 tR ∧ r topR = r0 topR) Wk
      (keeps_prog s.t s.top)
      (by
        rintro x r c' ⟨g1, g2, g3, g4⟩ hx
        have hR1 : ¬ Res (1 : Fin 1024) := by rw [res_iff]; decide
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold withRes; rw [if_neg (by decide), if_neg hR1, hx 1 (by unfold Wk; decide)]
          unfold strip; rw [if_neg hR1]; exact g1
        · unfold withRes; rw [if_neg (by decide), if_pos (by rw [res_iff]; decide)]; exact g2
        · unfold withRes; rw [if_neg (by decide), if_pos (by rw [res_iff]; decide)]; exact g3
        · unfold withRes; rw [if_neg (by decide), if_pos (by rw [res_iff]; decide)]; exact g4)
      (by
        rintro r ⟨g1, g2, g3, g4⟩ h
        exact step_ph0 hC D K r s.t s.top g1 g2 (htOf r g3) (htopOf r g4) h)
      p.length r0 (by rw [hpc0]; omega) hplen
      ⟨by rw [show (1 : Fin 1024) = ⟨(1 : Fin 3).val, by omega⟩ from rfl, r0_lo]; exact hval1,
        by rw [hr0ph]; rfl, rfl, rfl⟩
    rwa [hpc0, List.drop_zero] at this
  have hdet := runs_det (M hC D K) O _ r0 (encM s init σ) hruns
  rw [exec_wrap Res pcR p r0 _ (by rw [hpc0]; omega), exec_sP_prog, hpc0, Nat.zero_add] at hdet
  set xL := exec p (strip Res r0) (encM s init σ) with hxL
  have hs0 : (strip Res r0) 0 = q.encode 0 := by
    rw [← strip_setIn (encR s.t s.top init ans) q.encode 0]; rfl
  have hs1 : (strip Res r0) 1 = q.encode 1 := by
    rw [← strip_setIn (encR s.t s.top init ans) q.encode 1]; rfl
  have hs2 : (strip Res r0) 2 = q.encode 2 := by
    rw [← strip_setIn (encR s.t s.top init ans) q.encode 2]; rfl
  obtain ⟨L1, L2, L3, L4⟩ := look_exec H init hinit (strip Res r0) hs0 hs1 hs2
  rw [← hxL] at L1 L2 L3 L4
  rw [L1, L2] at hdet
  set rA := withRes Res pcR xL.1 r0 p.length with hrA
  have hlen : (wrapP Res pcR p).length = p.length := by simp [wrapP]
  rw [hlen] at hdet
  obtain ⟨e, rfl⟩ : ∃ e, fuel = p.length + (2 * OblivCircuit.Circuit.cost c + 2 * c.length + (e + 1 + 1) + 1) :=
    ⟨fuel - (p.length + 1 + (2 * OblivCircuit.Circuit.cost c + 2 * c.length) + 2), by omega⟩
  rw [hdet.run_prefix]
  -- registers after the program
  have hnotRes : ∀ i : Fin 1024, ¬ Res i → rA i = xL.1 i := by
    intro i hi; rw [hrA]; unfold withRes
    rw [if_neg (fun h => hi (by rw [h]; exact Fact.out)), if_neg hi]
  have hRes : ∀ i : Fin 1024, Res i → i ≠ pcR → rA i = r0 i := by
    intro i hi hne; rw [hrA]; unfold withRes; rw [if_neg hne, if_pos hi]
  have hrA1 : rA 1 = q.encode 1 := by
    rw [hnotRes 1 (by rw [res_iff]; decide), L4 1 (by unfold Wk; decide), hs1]
  -- skip into phase 1
  have hstepA : (M hC D K).step rA = .sample 1 Nat.one_pos fun _ => withRes Res pcR rA (toRb rA) 0 :=
    step_ph0_end hC D K rA s.t s.top (by rw [hrA1]; exact hval1)
      (by rw [hRes phR (by rw [res_iff]; decide) (by decide), hr0ph]; rfl)
      (htOf rA (hRes tR (by rw [res_iff]; decide) (by decide)))
      (htopOf rA (hRes topR (by rw [res_iff]; decide) (by decide)))
      (by rw [hrA]; exact pcOf_withRes Res pcR _ _ _ hplen)
  rw [Machine.run_succ_skip (M hC D K) O _ rA mA hstepA]
  set rB := withRes Res pcR rA (toRb rA) 0 with hrB
  have hrB_ne : ∀ i : Fin 1024, ¬ Res i → rB i = rA i := by
    intro i hi; rw [hrB]; unfold withRes
    rw [if_neg (fun h => hi (by rw [h]; exact Fact.out)), if_neg hi]
  have hrB_res : ∀ i : Fin 1024, Res i → i ≠ pcR → i ≠ phR → rB i = r0 i := by
    intro i hi hne hne2; rw [hrB]; unfold withRes; rw [if_neg hne, if_pos hi]
    unfold toRb; rw [Function.update_of_ne hne2, Function.update_of_ne hne2, hRes i hi hne]
  have hrBph : rB phR = wN w 1 := by
    rw [hrB]; unfold withRes; rw [if_neg (by decide), if_pos (by rw [res_iff]; decide)]
    unfold toRb; rw [Function.update_self]
  have hrB1 : rB 1 = q.encode 1 := by rw [hrB_ne 1 (by rw [res_iff]; decide), hrA1]
  have hrBt : rB tR = r0 tR := hrB_res tR (by rw [res_iff]; decide) (by decide) (by decide)
  have hrBtop : rB topR = r0 topR := hrB_res topR (by rw [res_iff]; decide) (by decide) (by decide)
  have hrBans : rB rAns = s.dat q.addr := by
    rw [hrB_ne rAns (by rw [res_iff]; decide), hnotRes rAns (by rw [res_iff]; decide), L3]
  have hrBlow : ∀ i : Fin 1024, Wk i → ¬ Res i → 3 ≤ i.val → i ≠ tR → i ≠ topR → i ≠ initR → rB i = z w := by
    intro i hw hr h3 h4 h5 h6
    rw [hrB_ne i hr, hnotRes i hr, L4 i hw]
    unfold strip; rw [if_neg hr, r0_hi i h3, encR_ge3 _ _ _ _ i h3 h4 h5 h6]
  have hClean : Clean rB := by
    intro i hi
    have := scratch_lt i hi
    exact hrBlow i (by unfold Wk; omega) (by rw [res_iff]; omega) (by omega)
      (by intro h; subst h; simp [tR] at this) (by intro h; subst h; simp [topR] at this)
      (by intro h; subst h; simp [initR] at this)
  have hidx : idx rB = 0 := by
    unfold idx
    rw [hrBlow iGh (by unfold Wk iGh; decide) (by rw [res_iff]; decide) (by decide) (by decide) (by decide) (by decide),
      hrBlow iG (by unfold Wk iG; decide) (by rw [res_iff]; decide) (by decide) (by decide) (by decide) (by decide)]
    rw [show (z w).val = 0 from rfl]; simp
  -- phase B: the rebuild circuit
  obtain ⟨sp1, sp2, -, -, -, sp6⟩ := rbc_spec (D := D) (K := K) hC j hRb
  set Q : Mach.Rg w → Prop := fun r => (r 1).val ≠ 2 ^ w - 1 ∧ (r phR).val = 1 ∧ r tR = r0 tR ∧
    r topR = r0 topR ∧ r rAns = s.dat q.addr with hQ
  have hQpres : ∀ r r' : Mach.Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r' := by
    rintro r r' hk ⟨q1, q2, q3, q4, q5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hk 1 (kept_of 1 (by decide))]; exact q1
    · rw [hk phR (kept_of phR (by decide))]; exact q2
    · rw [hk tR (kept_of tR (by decide))]; exact q3
    · rw [hk topR (kept_of topR (by decide))]; exact q4
    · rw [hk rAns (kept_of rAns (by decide))]; exact q5
  have hMQ : ∀ r, Q r → gateAt c (idx r) ≠ none → (M hC D K).step r = embedStep c r := by
    rintro r ⟨q1, q2, q3, -, -⟩ hg
    apply step_ph1 hC D K r j q1 q2 (by rw [htOf r q3])
    by_contra hcon
    apply hg
    unfold gateAt
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hcon)]; rfl
  have hQB : Q rB := ⟨by rw [hrB1]; exact hval1, by rw [hrBph]; exact wN_val (by omega), hrBt, hrBtop, hrBans⟩
  have hcirc := circuit_run c (M hC D K) O Q hQpres hMQ hclen sp1 sp2
    (fun g hg => by have := sp1 g hg; omega) c.length 0 rB mA c (by simp) rfl hQB hClean hidx (e + 1 + 1)
  rw [hcirc]
  -- phase C: skip to `fin` and halt
  set rC := setIdx rB c.length with hrC
  have hrCk : ∀ i : Fin 1024, i ≠ iG → i ≠ iGh → rC i = rB i := fun i h1 h2 => setIdx_kept _ _ _ h1 h2
  have hfin : fin K rC = encR (tNext K s.t) (topNext K s.t s.top) true (s.dat q.addr) := by
    unfold fin
    rw [htOf rC (by rw [hrCk tR (by decide) (by decide), hrBt]),
      htopOf rC (by rw [hrCk topR (by decide) (by decide), hrBtop]), hrCk rAns (by decide) (by decide), hrBans]
  have hend : ∀ m' : Mem w, (M hC D K).run O (e + 1 + 1) rC m' =
      PMF.pure (some (encR (tNext K s.t) (topNext K s.t s.top) true (s.dat q.addr), m', [])) := by
    intro m'
    have h1 : (M hC D K).step rC = .sample 1 Nat.one_pos fun _ => fin K rC :=
      step_ph1_end hC D K rC j (by rw [hrCk 1 (by decide) (by decide), hrB1]; exact hval1)
        (by rw [hrCk phR (by decide) (by decide), hrBph]; exact wN_val (by omega))
        (by rw [htOf rC (by rw [hrCk tR (by decide) (by decide), hrBt])])
        (by rw [hrC, idx_setIdx _ _ hclen])
    rw [Machine.run_succ_skip (M hC D K) O _ rC m' h1, hfin]
    apply Machine.run_succ_halt
    apply step_halt
    show (encR (tNext K s.t) (topNext K s.t s.top) true (s.dat q.addr) 1).val = 2 ^ w - 1
    unfold encR; simp only [if_neg (show (1 : Fin 1024).val ≠ 0 by decide), if_true]
    exact wN_val (by omega)
  simp_rw [hend]
  have hlaw := sp6 mA (IDB D) hIn hZ hQ0
  unfold RunD at hlaw
  have eL : ∀ t : OblivCircuit.Circuit.Tape c,
      (PMF.pure (some (encR (tNext K s.t) (topNext K s.t s.top) true (s.dat q.addr),
        OblivCircuit.Circuit.run c t mA, ([] : Trace)))).map (prependOut (circTrace c)) =
      PMF.pure (some (encR (tNext K s.t) (topNext K s.t s.top) true (s.dat q.addr),
        OblivCircuit.Circuit.run c t mA, circTrace c)) := by
    intro t; rw [PMF.pure_map]; simp [prependOut]
  simp_rw [eL]
  have eB : ∀ (G : OblivCircuit.Circuit.Tape c → Option (Mach.Rg w × Mem w × Trace)),
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape c)).bind (fun t => PMF.pure (G t)) =
        (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape c)).map G := fun G => rfl
  rw [eB, PMF.map_comp]
  rw [show (PMF.uniformOfFintype (Equiv.Perm (Fin (RLj D K j).nL))).map (fun π => some
      (encR (tNext K s.t) (topNext K s.t s.top) true (s.dat q.addr), outF (RLj D K j) mA π, trL s (revS s σ q) ++ circTrace c)) =
      ((PMF.uniformOfFintype (Equiv.Perm (Fin (RLj D K j).nL))).map (outF (RLj D K j) mA)).map
        (fun m' => some (encR (tNext K s.t) (topNext K s.t s.top) true (s.dat q.addr), m', trL s (revS s σ q) ++ circTrace c))
      by rw [PMF.map_comp]; rfl]
  rw [← hlaw, PMF.map_comp]
  congr 1

end PerfORAM.Run

end


-- ===== Solutions.PerfORAM.OutF =====
section

set_option autoImplicit false

/-! # PerfORAM.OutF — the final memory of a rebuild, region by region

For a layout `L` with `L.Ok` and `nA ≤ nW`: root record = `rootF`, inputs below level `j` = `0`,
level `j` = `levF`, everything between level `j` and the work regions unchanged, work regions `0`
(the gaps unchanged), lower DP tables `0`, DP table of level `j` = `dpF`. -/

namespace PerfORAM.Rebuild

open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt Circ

variable {w : ℕ} (L : RL) (hL : L.Ok) (hA : L.nA ≤ L.nW) (mem : ℕ → Word w) (π : Equiv.Perm (Fin L.nL))

include hL hA in
theorem outF_root (k : Fin sR) :
    outF L mem π (L.Rt + k) = rootF L (mπ L mem π) k := by
  have h1 := hL.hW; have h2 := hL.hW3; have h3 := hL.hRt; have h4 := hL.hDP; have h5 := hL.hnL
  have hk := k.2
  simp only [RL.nW, sR] at h1 h2 h3 h4 h5 hk
  unfold outF fillF innerF
  rw [if_neg (by (try simp only [RL.nW, sR]); omega), if_neg (by (try simp only [RL.nW, sR]); omega)]
  have := writeRecs_apply_in (writeRecs (writeRecs (mπ L mem π) L.DPj (dpF L (nLive L mem) (dslotπ L (nLive L mem) π)))
    L.Lb (levF L (mπ L mem π))) L.Rt (fun _ : Fin 1 => rootF L (mπ L mem π)) 0 k
  simp only [Fin.val_zero, mul_zero, add_zero] at this
  exact this

include hL hA in
theorem outF_low (a : ℕ) (h1 : L.Ub ≤ a) (h2 : a < L.Lb) : outF L mem π a = z w := by
  have e1 := hL.hW; have e2 := hL.hW3; have e3 := hL.hRt; have e4 := hL.hDP; have e5 := hL.hnL
  simp only [RL.nW, RL.Lb, sR] at e1 e2 e3 e4 e5 h2
  unfold outF fillF innerF
  rw [if_neg (by (try simp only [RL.nW, sR]); omega), if_neg (by (try simp only [RL.nW, sR]); omega)]
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega),
    writeRecs_apply_out _ _ _ _ (by omega)]
  unfold mπ
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega)]
  unfold preF fillF
  rw [if_neg (by (try simp only [sR]); omega), if_neg (by omega), if_pos (by (try simp only [sR]); omega)]

include hL hA in
theorem outF_lev (p : Fin L.nL) (k : Fin sR) :
    outF L mem π (L.Lb + sR * p + k) = levF L (mπ L mem π) p k := by
  have e1 := hL.hW; have e2 := hL.hW3; have e3 := hL.hRt; have e4 := hL.hDP; have e5 := hL.hnL
  have hp := p.2; have hk := k.2
  have hlt : sR * (p : ℕ) + k < sR * L.nL := by simp only [sR] at hk ⊢; omega
  simp only [RL.nW, RL.Lb, sR] at e1 e2 e3 e4 e5 hlt hk ⊢
  unfold outF fillF innerF
  split_ifs with c1 c2
  · exfalso; omega
  · exfalso; omega
  have hlt2 : L.Rt + 72 * 1 ≤ L.Ub + 72 * (L.nA - L.nL) + 72 * (p : ℕ) + k := by omega
  rw [writeRecs_apply_out _ _ _ _ (Or.inr hlt2)]
  have := writeRecs_apply_in (writeRecs (mπ L mem π) L.DPj (dpF L (nLive L mem) (dslotπ L (nLive L mem) π)))
    (L.Ub + 72 * (L.nA - L.nL)) (levF L (mπ L mem π)) p k
  exact this

include hL hA in
theorem outF_mid (a : ℕ) (h1 : L.Lb + sR * L.nL ≤ a) (h2 : a < L.Wb) : outF L mem π a = mem a := by
  have e1 := hL.hW; have e2 := hL.hW3; have e3 := hL.hRt; have e4 := hL.hDP; have e5 := hL.hnL
  simp only [RL.nW, RL.Lb, sR] at e1 e2 e3 e4 e5 h1
  unfold outF fillF innerF
  rw [if_neg (by (try simp only [RL.nW, sR]); omega), if_neg (by (try simp only [RL.nW, sR]); omega)]
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega),
    writeRecs_apply_out _ _ _ _ (by omega)]
  unfold mπ
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega)]
  unfold preF fillF
  rw [if_neg (by (try simp only [sR]); omega), if_neg (by omega), if_neg (by (try simp only [sR]); omega)]
  unfold pre3 pre2 pre1
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega)]

include hL hA in
/-- The gap between the root record and the inputs is unchanged. -/
theorem outF_gap (a : ℕ) (h1 : L.Rt + sR ≤ a) (h2 : a < L.Ub) : outF L mem π a = mem a := by
  have e1 := hL.hW; have e2 := hL.hW3; have e3 := hL.hRt; have e4 := hL.hDP; have e5 := hL.hnL
  simp only [RL.nW, RL.Lb, sR] at e1 e2 e3 e4 e5 h1
  unfold outF fillF innerF
  rw [if_neg (by (try simp only [RL.nW, sR]); omega), if_neg (by (try simp only [RL.nW, sR]); omega)]
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega),
    writeRecs_apply_out _ _ _ _ (by omega)]
  unfold mπ
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega)]
  unfold preF fillF
  rw [if_neg (by (try simp only [sR]); omega), if_neg (by omega), if_neg (by (try simp only [sR]); omega)]
  unfold pre3 pre2 pre1
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega)]

include hL hA in
/-- Work area: zero on the two work regions, unchanged in the gaps. -/
theorem outF_work (a : ℕ) (h1 : L.Wb ≤ a) (h2 : a < L.DPlo) :
    outF L mem π a = if a < L.Wb + sR * (L.nW + 2) ∨ (L.W3b ≤ a ∧ a < L.W3b + sR * L.nW) then z w else mem a := by
  have e1 := hL.hW; have e2 := hL.hW3; have e3 := hL.hRt; have e4 := hL.hDP; have e5 := hL.hnL
  simp only [RL.nW, RL.Lb, sR] at e1 e2 e3 e4 e5 hA
  unfold outF fillF
  by_cases c1 : L.W3b ≤ a ∧ a < L.W3b + sR * L.nW
  · rw [if_pos c1, if_pos (Or.inr c1)]
  · rw [if_neg c1]
    by_cases c2 : L.Wb ≤ a ∧ a < L.Wb + sR * (L.nW + 2)
    · rw [if_pos c2, if_pos (Or.inl c2.2)]
    · rw [if_neg c2, if_neg (by simp only [RL.nW, sR] at c1 c2 ⊢; omega)]
      simp only [RL.nW, sR] at c1 c2
      unfold innerF
      rw [writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
        writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega),
        writeRecs_apply_out _ _ _ _ (by omega)]
      unfold mπ
      rw [writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega)]
      unfold preF fillF
      rw [if_neg (by (try simp only [sR]); omega), if_neg (by omega), if_neg (by (try simp only [sR]); omega)]
      unfold pre3 pre2 pre1
      rw [writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega),
        writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
        writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega)]

include hL hA in
theorem outF_dplow (a : ℕ) (h1 : L.DPlo ≤ a) (h2 : a < L.DPhi) : outF L mem π a = z w := by
  have e1 := hL.hW; have e2 := hL.hW3; have e3 := hL.hRt; have e4 := hL.hDP; have e5 := hL.hnL
  simp only [RL.nW, RL.Lb, sR] at e1 e2 e3 e4 e5 hA
  unfold outF fillF innerF
  rw [if_neg (by (try simp only [RL.nW, sR]); omega), if_neg (by (try simp only [RL.nW, sR]); omega)]
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega),
    writeRecs_apply_out _ _ _ _ (by omega)]
  unfold mπ
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega)]
  unfold preF fillF
  rw [if_neg (by (try simp only [sR]); omega), if_pos (by omega)]

include hL hA in
theorem outF_dpj (c : Fin L.nL) :
    outF L mem π (L.DPj + c) =
      if h : (c : ℕ) < L.nL - nLive L mem then wN w (π.symm ⟨c, by omega⟩ : ℕ) else z w := by
  have e1 := hL.hW; have e2 := hL.hW3; have e3 := hL.hRt; have e4 := hL.hDP; have e5 := hL.hnL
  have hc := c.2
  simp only [RL.nW, RL.Lb, sR] at e1 e2 e3 e4 e5 hA
  unfold outF fillF innerF
  rw [if_neg (by (try simp only [RL.nW, sR]); omega), if_neg (by (try simp only [RL.nW, sR]); omega)]
  rw [writeRecs_apply_out _ _ _ _ (by (try simp only [sR]); omega),
    writeRecs_apply_out _ _ _ _ (by (try simp only [RL.Lb, sR]); omega)]
  have := writeRecs_apply_in (mπ L mem π) L.DPj (dpF L (nLive L mem) (dslotπ L (nLive L mem) π)) c 0
  simp only [Fin.val_zero, add_zero, mul_one, one_mul] at this
  rw [this]
  unfold dpF dslotπ
  rfl

end PerfORAM.Rebuild

end


-- ===== Solutions.PerfORAM.RbInp =====
section

set_option autoImplicit false

/-! # PerfORAM.RbInp — U3e (part 1): the rebuild input after the lookup

The memory `mA = mAt s σ q init D (D·nL s)` left by the lookup: cell `0` and the compaction window
are zero; the unit records are the path blocks (`mA_unit`); a level record is consumed if probed,
otherwise the encoded slot (`mA_lev`); a live level record is a block that sits in that level, off
the access path (`lev_live`). -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt

variable {w N D K : ℕ} {s : St w N D K} {σ : Hid (nn D K)} {q : Req w N}

theorem encM_zero_of (init : Bool) (a : ℕ) (h1 : a < Rt ∨ (Rt + 72 ≤ a ∧ a < lvB D 1) ∨
    (lvB D (K + 1) ≤ a ∧ a < dpB D K 1) ∨ dpB D K (K + 1) ≤ a) : encM s init σ a = z w := by
  have g1 := dp_gt (D := D) (K := K)
  have g2 := lvB_mono (D := D) (show 1 ≤ K + 1 by omega)
  have g3 := lvB_one (D := D)
  have g4 : dpB D K 1 ≤ dpB D K (K + 1) := by
    unfold dpB
    have : 2 ^ 1 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : D * (2 ^ 1 - 2) ≤ D * (2 ^ (K + 1) - 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hRt : Rt = 1 := rfl
  have hUb : Ub = 145 := rfl
  unfold encM
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem mAt_low (H : LH s σ q) (init : Bool) (u n a : ℕ) (ha : a < Ub) (h0 : a ≠ Rt + 1 ∧ a ≠ Rt + 2) :
    mAt s σ q init u n a = encM s init σ a := by
  unfold mAt
  rw [if_neg (by omega), if_neg (by omega), if_neg]
  rintro ⟨i, -, hl, -⟩
  have := (slB_le (s := s) (σ := σ) (q := q) H.hD i).1
  omega

theorem mA_zero (H : LH s σ q) (init : Bool) (u n : ℕ) : mAt s σ q init u n 0 = z w := by
  rw [mAt_low H init u n 0 (by decide) (by decide)]
  exact encM_zero_of init 0 (Or.inl (by decide))

theorem mA_high (H : LH s σ q) (init : Bool) (u n a : ℕ) (ha : Qb D K ≤ a) : mAt s σ q init u n a = z w := by
  have h1 := dp_gt (D := D) (K := K)
  have h2 := lvB_mono (D := D) (show 1 ≤ K + 1 by omega)
  have h3 := lvB_one (D := D)
  have h4 : dpB D K 1 ≤ Qb D K := by
    unfold Qb dpB
    have : 2 ^ 1 ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : D * (2 ^ 1 - 2) ≤ D * (2 ^ (K + 1) - 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  unfold mAt
  rw [if_neg (by unfold Rt Ub at *; omega), if_neg (by omega), if_neg]
  · exact encM_zero_of init a (Or.inr (Or.inr (Or.inr (by unfold Qb at ha; exact ha))))
  rintro ⟨i, -, -, hr⟩
  have := (slB_le (s := s) (σ := σ) (q := q) H.hD i).2
  omega

theorem mA_unit (H : LH s σ q) (init : Bool) (n d x : ℕ) (hd : d < D) (hx : x < 72) :
    mAt s σ q init D n (Ub + 72 * d + x) = uRec s σ q d x := by
  unfold mAt
  have hUb : Ub = 145 := rfl
  have e1 : (Ub + 72 * d + x - Ub) / 72 = d := by omega
  have e2 : (Ub + 72 * d + x - Ub) % 72 = x := by omega
  rw [if_neg (by unfold Rt; omega), if_pos ⟨by omega, by omega, by rw [e1]; omega⟩, e1, e2]

/-- Probe `n` hits slot `p` of level `k`. -/
def Probed (s : St w N D K) (σ : Hid (nn D K)) (q : Req w N) (k p : ℕ) : Prop :=
  ∃ n, n < Abs.r s ∧ kN s n = k ∧ revS s σ q n = p

open Classical in
theorem mA_lev (H : LH s σ q) (init : Bool) (k p x : ℕ) (hk : 1 ≤ k) (hkK : k ≤ K) (hp : p < D * 2 ^ k)
    (hx : x < 72) :
    mAt s σ q init D (D * nL s) (lvB D k + 72 * p + x) =
      if Probed s σ q k p then (if x = 1 then wN w 3 else z w)
      else (if full s k then slotRec s σ k p ⟨x, hx⟩ else z w) := by
  have h1 := lvB_mono (D := D) hk
  have h3 := lvB_one (D := D)
  have hUb : Ub = 145 := rfl
  have hoff : (lvB D k + 72 * p + x - Ub) % 72 = x := by
    rw [lvB_sub]; omega
  unfold mAt
  rw [if_neg (by unfold Rt; omega), if_neg (by omega)]
  have hiff : (∃ i, i < D * nL s ∧ slB s σ q i ≤ lvB D k + 72 * p + x ∧ lvB D k + 72 * p + x < slB s σ q i + 72) ↔
      Probed s σ q k p := by
    constructor
    · rintro ⟨i, hi, hl, hr⟩
      have hir : i < Abs.r s := hi
      have := slot_addr_inj H.hD (revS_lt H i hir) hp (x := lvB D k + 72 * p + x - slB s σ q i) (x' := x)
        (by omega) hx (by unfold slB at hl hr ⊢; omega)
      exact ⟨i, hir, this.1, this.2.1⟩
    · rintro ⟨i, hi, hk', hp'⟩
      refine ⟨i, hi, ?_, ?_⟩ <;> (unfold slB; rw [hk', hp']; omega)
  by_cases hP : Probed s σ q k p
  · rw [if_pos (hiff.mpr hP), if_pos hP, hoff]
    try (split_ifs <;> rfl)
  · rw [if_neg (fun h => hP (hiff.mp h)), if_neg hP, encM_lv s init σ H.hD k p x hk hkK hp hx]

theorem tag_wN (h : 3 < 2 ^ w) (c : ℕ) (hc : c ≤ 3) : (wN w c).val = c := wN_val (by omega)

theorem slotOf_elemOf (k p : ℕ) (hkK : k ≤ K) (hp : p < D * 2 ^ k) : slotOf σ k (elemOf σ k p) = p := by
  unfold elemOf slotOf
  split_ifs with h1 h2
  · simp
  · exfalso; apply h2; exact ⟨by omega, Fin.isLt _⟩
  · exfalso; exact h1 ⟨by omega, hp⟩
  · exfalso; exact h1 ⟨by omega, hp⟩

open Classical in
/-- A live level record: a block sitting in that level, off the access path. -/
theorem lev_live (H : LH s σ q) (init : Bool) (k p : ℕ) (hk : 1 ≤ k) (hkK : k ≤ K) (hp : p < D * 2 ^ k)
    (h3 : 3 < 2 ^ w)
    (ht : tagv (fun x : Fin sR => mAt s σ q init D (D * nL s) (lvB D k + 72 * p + x)) = 1) :
    ∃ b, (fun x : Fin sR => mAt s σ q init D (D * nL s) (lvB D k + 72 * p + x)) = liveRec s σ b p ∧
      s.loc b = k ∧ onPathB D q.addr b = false ∧ b ∈ s.ids k ∧ p = slotOf σ k ((s.ids k).idxOf b) := by
  change (mAt s σ q init D (D * nL s) (lvB D k + 72 * p + 1)).val = 1 at ht
  rw [mA_lev H init k p 1 hk hkK hp (by norm_num)] at ht
  by_cases hP : Probed s σ q k p
  · rw [if_pos hP, if_pos rfl, tag_wN h3 3 le_rfl] at ht; omega
  rw [if_neg hP] at ht
  by_cases hf : full s k
  · rw [if_pos hf] at ht
    unfold slotRec at ht
    by_cases hr : revd s k p
    · rw [if_pos hr] at ht; simp [conRec, tag_wN h3 3 le_rfl] at ht
    rw [if_neg hr] at ht
    by_cases he : elemOf σ k p < (s.ids k).length
    · set e := elemOf σ k p with hedef
      set b := (s.ids k).getD e 0 with hb
      have hbget : b = (s.ids k)[e]'he := by rw [hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]; rfl
      have hpe : p = slotOf σ k e := (slotOf_elemOf k p hkK hp).symm
      have hloc : s.loc b = k := by
        by_contra hne
        obtain ⟨x, hx, hxk, hxe⟩ := H.hu k hf e he (by rw [← hbget]; exact hne)
        apply hr
        refine ⟨x, hx, hxk, ?_⟩
        obtain ⟨hxl, hxs⟩ := (Glue.mem_consR (nn D K)).mp H.hσ x hx
        rw [sigma_val, hxk, hxe] at hxs
        rw [hpe, hxs]
      have hmem : b ∈ s.ids k := by rw [hbget]; exact List.getElem_mem he
      have hidx : (s.ids k).idxOf b = e := by
        rw [hbget]; exact (H.hs.hnodup k).idxOf_getElem e he
      refine ⟨b, ?_, hloc, ?_, hmem, by rw [hidx]; exact hpe⟩
      · funext x
        rw [mA_lev H init k p x hk hkK hp x.2, if_neg hP, if_pos hf]
        unfold slotRec; rw [if_neg hr, if_pos he]
      · by_contra hpath
        rw [Bool.not_eq_false] at hpath
        obtain ⟨d, hd, hpd⟩ := (onPathB_iff _ _).mp hpath
        obtain ⟨i, hi1, hi2⟩ := exists_probe s k hf hkK d hd
        apply hP
        refine ⟨i, i.2, hi2, ?_⟩
        unfold revS eeN
        have hb' : pid D q.addr (D - 1 - Abs.jd s i) = b := by rw [hi1, show D - 1 - (D - 1 - d) = d by omega, hpd]
        rw [hb', hi2, if_pos hloc, hidx, ← hpe]
    · rw [if_neg he] at ht; simp [dumRec, tag_wN h3 2 (by norm_num)] at ht
  · rw [if_neg hf] at ht; simp [z, OblivCircuit.Word.zero] at ht

/-! ### Schedule facts -/

theorem jS_le (hs : Inv s) : jS s ≤ K := by
  unfold jS
  by_cases h : s.t + 1 = 2 ^ (K - 1)
  · rw [jOf_top s.t h]
  · exact (jOf_facts s.t hs.ht h).2.1.le

theorem jS_notfull (hs : Inv s) (h : jS s < K) : ¬ full s (jS s) := by
  have hne : s.t + 1 ≠ 2 ^ (K - 1) := by intro he; unfold jS at h; rw [jOf_top s.t he] at h; omega
  obtain ⟨h1, h2, h3, h4⟩ := jOf_facts s.t hs.ht hne
  unfold full jS
  rw [not_full_j s.t s.top _ h1 h2 h3 h4]; simp

theorem full_step_j (hs : Inv s) (hK : 2 ≤ K) (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) :
    full (stepR s q R1) (jS s) := by
  by_cases h : s.t + 1 = 2 ^ (K - 1)
  · have hj : jS s = K := jOf_top s.t h
    rw [hj, full_K _ (by omega)]
    simp [stepR, h]
  · obtain ⟨h1, h2, h3, h4⟩ := jOf_facts s.t hs.ht h
    unfold full
    simp only [stepR, if_neg h]
    exact (fullB_succ s.t _ _ h1 h2 h3 h4 _).mpr (Or.inl rfl)

/-! ### Input records of the rebuild -/

theorem lev_decomp (hD : 1 ≤ D) (j i : ℕ) (h1 : D ≤ i) (h2 : i < D * (2 ^ (j + 1) - 1)) :
    ∃ k p, 1 ≤ k ∧ k ≤ j ∧ p < D * 2 ^ k ∧ i = D * (2 ^ k - 1) + p := by
  set k := Nat.log 2 (i / D + 1) with hk
  have hq1 : 1 ≤ i / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlo : 2 ^ k ≤ i / D + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : i / D + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hdm := Nat.div_add_mod i D
  have hml := Nat.mod_lt i (show 0 < D by omega)
  have hk1 : 1 ≤ k := by
    by_contra hc
    have : k = 0 := by omega
    rw [this] at hhi; omega
  have hkj : k ≤ j := by
    by_contra hc
    have : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : D * (i / D) ≤ i := Nat.mul_div_le i D
    have h3 : i / D < 2 ^ (j + 1) - 1 := by
      by_contra hc2
      have : D * (2 ^ (j + 1) - 1) ≤ D * (i / D) := Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  have e1 : D * (2 ^ k - 1) ≤ D * (i / D) := Nat.mul_le_mul_left _ (by omega)
  have e2 : D * (i / D + 1) ≤ D * (2 ^ (k + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
  have e3 : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega
  rw [e3, Nat.mul_add] at e2
  refine ⟨k, i - D * (2 ^ k - 1), hk1, hkj, ?_, by omega⟩
  rw [Nat.mul_add, Nat.mul_one] at e2
  omega

theorem uRec_tag (d : ℕ) : uRec s σ q d 1 = wN w 1 ∧ uRec s σ q d 2 = wN w (pid D q.addr d) := by
  unfold uRec fdRec
  constructor <;> (rw [if_neg (by omega)]; split_ifs <;> simp [liveRec, frRec])

theorem pid_lt (H : LH s σ q) (d : ℕ) (hd : d < D) : pid D q.addr d < 2 ^ (D + 1) := by
  have := pid_bounds (D := D) q.addr d H.ha hd.le
  have : 2 ^ (D - d + 1) ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- A live input record of the rebuild of level `jS s`. -/
theorem input_live (H : LH s σ q) (init : Bool) (hK : 2 ≤ K) (hIw : 4 * 2 ^ (D + 1) < 2 ^ w)
    (i : Fin (RLj D K (jS s)).nA)
    (ht : tagv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) i) = 1) :
    ∃ b, idv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) i) = b ∧ b ∈ blk D ∧
      locN s q.addr b = jS s ∧ ((i : ℕ) < D → b = pid D q.addr i) ∧
      (D ≤ (i : ℕ) → onPathB D q.addr b = false ∧
        ∃ k p, (i : ℕ) = D * (2 ^ k - 1) + p ∧ s.loc b = k ∧ p = slotOf σ k ((s.ids k).idxOf b)) := by
  have hi := i.2
  have h3 : 3 < 2 ^ w := by have : 8 ≤ 4 * 2 ^ (D + 1) := by have := Nat.one_le_two_pow (n := D + 1); omega
                            omega
  have hjK := jS_le H.hs
  have hj1 := jS_pos (by omega) s
  by_cases hiD : (i : ℕ) < D
  · -- unit record
    have hrec : inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) i = fun x : Fin sR => uRec s σ q i x := by
      funext x
      show mAt s σ q init D (D * nL s) (Ub + 72 * (i : ℕ) + x) = _
      exact mA_unit H init _ i x hiD x.2
    obtain ⟨-, t2⟩ := uRec_tag (s := s) (σ := σ) (q := q) i
    have hb := pid_mem_blk (D := D) q.addr i H.ha hiD
    refine ⟨pid D q.addr i, ?_, hb, ?_, fun _ => rfl, fun h => absurd h (by omega)⟩
    · rw [hrec]; unfold idv; simp only; rw [show ((2 : Fin sR) : ℕ) = 2 from rfl, t2]; exact wN_val (by have := pid_lt H i hiD; omega)
    · unfold locN; rw [if_pos (Or.inl ((onPathB_iff _ _).mpr ⟨i, hiD, rfl⟩))]
  · -- level record
    push Not at hiD
    obtain ⟨k, p, hk1, hkj, hp, hip⟩ := lev_decomp H.hD (jS s) i hiD (by simpa [RLj] using hi)
    have hkK : k ≤ K := by omega
    have haddr : ∀ x : ℕ, Ub + 72 * (i : ℕ) + x = lvB D k + 72 * p + x := by
      intro x; rw [hip]; unfold lvB; ring
    have hrec : inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) i =
        fun x : Fin sR => mAt s σ q init D (D * nL s) (lvB D k + 72 * p + x) := by
      funext x; show mAt s σ q init D (D * nL s) (Ub + 72 * (i : ℕ) + x) = _; rw [haddr]
    rw [hrec] at ht ⊢
    obtain ⟨b, hb, hloc, hpath, hmem, hpe⟩ := lev_live H init k p hk1 hkK hp h3 ht
    have hb0 : s.loc b ≠ 0 := by omega
    have hblk := (H.hs.hloc b hb0).1
    refine ⟨b, ?_, hblk, ?_, fun h => absurd h (by omega), fun _ => ⟨hpath, k, p, hip, hloc, hpe⟩⟩
    · rw [hb]; unfold idv liveRec
      have : b < 2 ^ (D + 1) := (Finset.mem_Ico.mp hblk).2
      exact wN_val (by omega)
    · have hc : s.loc b < jS s ∨ jS s = K := by
        rcases Nat.lt_or_ge k (jS s) with h | h
        · left; omega
        · right
          by_contra hne
          have hkj' : k = jS s := by omega
          exact jS_notfull H.hs (by omega) (by rw [← hkj', ← hloc]; exact (H.hs.hloc b hb0).2.2)
      unfold locN
      rw [if_pos (Or.inr ⟨hb0, hc⟩)]

theorem input_inj (H : LH s σ q) (init : Bool) (hK : 2 ≤ K) (hIw : 4 * 2 ^ (D + 1) < 2 ^ w)
    (a b : Fin (RLj D K (jS s)).nA)
    (ha : tagv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) a) = 1)
    (hb : tagv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) b) = 1)
    (he : idv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) a) =
      idv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) b)) : a = b := by
  obtain ⟨x, hx, -, -, hxu, hxl⟩ := input_live H init hK hIw a ha
  obtain ⟨y, hy, -, -, hyu, hyl⟩ := input_live H init hK hIw b hb
  rw [hx, hy] at he; subst he
  apply Fin.ext
  rcases Nat.lt_or_ge (a : ℕ) D with h1 | h1 <;> rcases Nat.lt_or_ge (b : ℕ) D with h2 | h2
  · have e1 := hxu h1; have e2 := hyu h2; rw [e1] at e2
    exact pid_inj (D := D) q.addr _ _ H.ha h1.le h2.le e2
  · have := (hyl h2).1; rw [hxu h1] at this
    have : onPathB D q.addr (pid D q.addr a) = true := (onPathB_iff _ _).mpr ⟨a, h1, rfl⟩
    simp_all
  · have := (hxl h1).1; rw [hyu h2] at this
    have : onPathB D q.addr (pid D q.addr b) = true := (onPathB_iff _ _).mpr ⟨b, h2, rfl⟩
    simp_all
  · obtain ⟨-, k, p, e1, l1, p1⟩ := hxl h1
    obtain ⟨-, k', p', e2, l2, p2⟩ := hyl h2
    rw [l1] at l2; subst l2; rw [← p1] at p2; omega

theorem ids_len (H : LH s σ q) (hK : 2 ≤ K) (hcap : 2 ^ (D + 1) ≤ D * 2 ^ (K - 1)) :
    (idsN s q.addr (jS s)).length ≤ D * 2 ^ (jS s - 1) := by
  have hv := rev_mem_Vpub (ee_lt s H.hs q.addr) (hfresh s H.hs q.addr) (hdist s H.hs q.addr H.ha) H.hσ
  have hI := inv_step H.hD hK hcap s H.hs q H.ha _ hv
  exact hI.hlen _ (full_step_j H.hs hK _)

theorem nLive_le (H : LH s σ q) (init : Bool) (hK : 2 ≤ K) (hIw : 4 * 2 ^ (D + 1) < 2 ^ w)
    (hcap : 2 ^ (D + 1) ≤ D * 2 ^ (K - 1)) :
    nLive (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) ≤ D * 2 ^ (jS s - 1) := by
  classical
  unfold nLive
  refine le_trans ?_ (ids_len H hK hcap)
  unfold idsN; rw [if_pos rfl, len_sort_filter]
  refine Finset.card_le_card_of_injOn (fun i => idv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) i)) ?_ ?_
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb, hblk, hloc, -, -⟩ := input_live H init hK hIw i hi'
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    rw [hb]; exact ⟨hblk, hloc⟩
  · intro i hi i' hi' he
    exact input_inj H init hK hIw i i' (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2 he

theorem rbIn (H : LH s σ q) (init : Bool) (hK : 2 ≤ K) (hcap : 2 ^ (D + 1) ≤ D * 2 ^ (K - 1))
    (hBw : D * 2 ^ K + 4 * 2 ^ (D + 1) + 8 < 2 ^ w) :
    RbIn (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) (IDB D) := by
  have hIw : 4 * 2 ^ (D + 1) < 2 ^ w := by omega
  have hjK := jS_le H.hs
  have hpj : 2 ^ jS s ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hjK
  have hpj' : D * 2 ^ jS s ≤ D * 2 ^ K := Nat.mul_le_mul_left _ hpj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (nLive_le H init hK hIw hcap).trans ?_
    show D * 2 ^ (jS s - 1) ≤ D * 2 ^ jS s
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro a ha
    obtain ⟨b, hb, hblk, -⟩ := input_live H init hK hIw a ha
    rw [hb]; have := Finset.mem_Ico.mp hblk; unfold IDB; omega
  · intro a b ha hb he; exact input_inj H init hK hIw a b ha hb he
  · have h1 : 1 < 2 ^ w := by omega
    have r1 : mAt s σ q init D (D * nL s) (Rt + 1) = wN w 1 := by unfold mAt; rw [if_pos (Or.inl rfl)]
    have r2 : mAt s σ q init D (D * nL s) (Rt + 2) = wN w 1 := by unfold mAt; rw [if_pos (Or.inr rfl)]
    constructor
    · show (mAt s σ q init D (D * nL s) (Rt + 1)).val = 1; rw [r1]; exact wN_val h1
    · show (mAt s σ q init D (D * nL s) (Rt + 2)).val = 1; rw [r2]; exact wN_val h1
  · show D * 2 ^ jS s + 4 * IDB D + 8 ≤ D * 2 ^ jS s + 4 * IDB D + 8; exact le_rfl
  · show D * 2 ^ jS s + 4 * IDB D + 8 < 2 ^ w; unfold IDB; omega
  · show jS s < 2 ^ w; have := H.hKw; omega

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.RbOut =====
section

set_option autoImplicit false

/-! # PerfORAM.RbOut — U3e (part 2): every block that moves to level `jS s` is a live input

`input_surj`: each block `b` with `locN s a b = jS s` is the id of a live input record of the rebuild.
With `input_live`/`input_inj` this gives `nLive = |idsN s a (jS s)|`. -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt

variable {w N D K : ℕ} {s : St w N D K} {σ : Hid (nn D K)} {q : Req w N}

theorem len_le (H : LH s σ q) (k : ℕ) (hf : full s k) : (s.ids k).length ≤ D * 2 ^ k := by
  have := H.hs.hlen k hf
  have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : D * 2 ^ (k - 1) ≤ D * 2 ^ k := Nat.mul_le_mul_left _ this
  omega

/-- The slot of a block sitting in level `k` is neither revealed nor probed. -/
theorem home_free (H : LH s σ q) (b : ℕ) (hb0 : s.loc b ≠ 0) (hpath : onPathB D q.addr b = false) :
    ¬ revd s (s.loc b) (slotOf σ (s.loc b) ((s.ids (s.loc b)).idxOf b)) ∧
      ¬ Probed s σ q (s.loc b) (slotOf σ (s.loc b) ((s.ids (s.loc b)).idxOf b)) := by
  set k := s.loc b with hk
  obtain ⟨hblk, hkK, hf⟩ := H.hs.hloc b hb0
  rw [← hk] at hkK hf
  have hmem : b ∈ s.ids k := H.hs.hmem b hb0
  have hidx : (s.ids k).idxOf b < (s.ids k).length := List.idxOf_lt_length_of_mem hmem
  have hlen := len_le H k hf
  have hget : (s.ids k)[(s.ids k).idxOf b]'hidx = b := List.getElem_idxOf hidx
  have hie : (s.ids k).idxOf b < D * 2 ^ k := by omega
  clear_value k
  constructor
  · rintro ⟨x, hx, hxk, hxp⟩
    obtain ⟨hxl, hxs⟩ := (Glue.mem_consR (nn D K)).mp H.hσ x hx
    rw [sigma_val, hxk, hxp] at hxs
    have hxl' : x.2.1 < D * 2 ^ k := by unfold nn at hxl; rw [hxk] at hxl; exact hxl
    have he := slotOf_inj (σ := σ) k _ _ hkK hxl' hie hxs
    obtain ⟨-, hr⟩ := H.hs.hRel x hx
    rw [hxk, he] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [hget] at h2; exact h2 hk.symm
    · omega
  · rintro ⟨n, hn, hkn, hp⟩
    unfold revS at hp
    rw [hkn] at hp
    have hel := eeN_lt H n hn
    rw [hkn] at hel
    have he := slotOf_inj (σ := σ) k _ _ hkK hel hie hp
    unfold eeN at he
    rw [hkn] at he
    split_ifs at he with hP
    · have hPm : pid D q.addr (D - 1 - jd s n) ∈ s.ids k := by
        rw [← hP]; exact H.hs.hmem _ (by rw [hP]; omega)
      have : pid D q.addr (D - 1 - jd s n) = b := by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hPm)
        have h2 : (s.ids k)[(s.ids k).idxOf (pid D q.addr (D - 1 - jd s n))]'(List.idxOf_lt_length_of_mem hPm) =
            (s.ids k)[(s.ids k).idxOf b]'hidx := by simp only [he]
        rw [h1, hget] at h2; exact h2
      have hon : onPathB D q.addr b = true := by
        rw [← this]; refine (onPathB_iff _ _).mpr ⟨D - 1 - jd s n, ?_, rfl⟩
        have := H.hD; omega
      rw [hon] at hpath; exact absurd hpath (by decide)
    · omega

theorem liveRec_tag (h3 : 3 < 2 ^ w) (b p : ℕ) (hb : b < 2 ^ w) :
    tagv (liveRec s σ b p) = 1 ∧ idv (liveRec s σ b p) = b := by
  unfold tagv idv liveRec
  refine ⟨?_, ?_⟩
  · simp only [show ((1 : Fin sR) : ℕ) = 1 from rfl, if_true]; exact wN_val (by omega)
  · simp only [show ((2 : Fin sR) : ℕ) = 2 from rfl]; simp only [if_neg (show (2:ℕ) ≠ 1 by decide), if_true]
    exact wN_val hb

open Classical in
theorem input_surj (H : LH s σ q) (init : Bool) (hIw : 4 * 2 ^ (D + 1) < 2 ^ w)
    (b : ℕ) (hb : locN s q.addr b = jS s) :
    ∃ i : Fin (RLj D K (jS s)).nA, tagv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) i) = 1 ∧
      idv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) i) = b := by
  have h3 : 3 < 2 ^ w := by have : 8 ≤ 4 * 2 ^ (D + 1) := by have := Nat.one_le_two_pow (n := D + 1); omega
                            omega
  have hjK := jS_le H.hs
  have hj1 := jS_pos (by have := H.hK; omega) s
  have hpj : 1 ≤ 2 ^ jS s := Nat.one_le_two_pow
  have hpj2 : 2 ^ (jS s + 1) = 2 * 2 ^ jS s := by rw [pow_succ]; ring
  by_cases hpath : onPathB D q.addr b = true
  · obtain ⟨d, hd, rfl⟩ := (onPathB_iff _ _).mp hpath
    have hdA : d < (RLj D K (jS s)).nA := by
      show d < D * (2 ^ (jS s + 1) - 1)
      have : D * 1 ≤ D * (2 ^ (jS s + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    refine ⟨⟨d, hdA⟩, ?_⟩
    have hrec : inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) ⟨d, hdA⟩ = fun x : Fin sR => uRec s σ q d x := by
      funext x
      show mAt s σ q init D (D * nL s) (Ub + 72 * d + x) = _
      exact mA_unit H init _ d x hd x.2
    obtain ⟨t1, t2⟩ := uRec_tag (s := s) (σ := σ) (q := q) d
    rw [hrec]; unfold tagv idv
    refine ⟨?_, ?_⟩
    · show (uRec s σ q d 1).val = 1
      rw [t1]; exact wN_val (by omega)
    · show (uRec s σ q d 2).val = _
      rw [t2]; exact wN_val (by have := pid_lt H d hd; omega)
  · rw [Bool.not_eq_true] at hpath
    have hloc : s.loc b ≠ 0 ∧ s.loc b ≤ jS s := by
      unfold locN at hb
      split_ifs at hb with hc
      · rcases hc with hc | ⟨hc1, hc2⟩
        · rw [hpath] at hc; exact absurd hc (by decide)
        · have := (H.hs.hloc b hc1).2.1; exact ⟨hc1, by omega⟩
      · omega
    set k := s.loc b with hk
    obtain ⟨hblk, hkK, hf⟩ := H.hs.hloc b hloc.1
    rw [← hk] at hkK hf
    have hmem : b ∈ s.ids k := H.hs.hmem b hloc.1
    have hidx : (s.ids k).idxOf b < (s.ids k).length := List.idxOf_lt_length_of_mem hmem
    have hlen := len_le H k hf
    set p := slotOf σ k ((s.ids k).idxOf b) with hp
    have hpl : p < D * 2 ^ k := slotOf_lt _ _ hkK (by omega)
    have hk1 : 1 ≤ k := by omega
    obtain ⟨hnr, hnP⟩ := home_free H b hloc.1 hpath
    rw [← hk, ← hp] at hnr hnP
    have hpk : 2 ^ k ≤ 2 ^ jS s := Nat.pow_le_pow_right (by norm_num) hloc.2
    have hk2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hk1' : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hiA : D * (2 ^ k - 1) + p < (RLj D K (jS s)).nA := by
      show _ < D * (2 ^ (jS s + 1) - 1)
      have : D * (2 ^ k - 1) + D * 2 ^ k = D * (2 ^ (k + 1) - 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have : D * (2 ^ (k + 1) - 1) ≤ D * (2 ^ (jS s + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    refine ⟨⟨_, hiA⟩, ?_⟩
    have hrec : inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) ⟨_, hiA⟩ = liveRec s σ b p := by
      funext x
      show mAt s σ q init D (D * nL s) (Ub + 72 * (D * (2 ^ k - 1) + p) + x) = _
      rw [show Ub + 72 * (D * (2 ^ k - 1) + p) + (x : ℕ) = lvB D k + 72 * p + x by unfold lvB; ring,
        mA_lev H init k p x hk1 hkK hpl x.2, if_neg hnP, if_pos hf]
      unfold slotRec
      rw [if_neg hnr, hp, elemOf_slotOf _ _ hkK (by omega), if_pos hidx]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      exact List.getElem_idxOf hidx
    rw [hrec]
    exact liveRec_tag h3 b p (by have := (Finset.mem_Ico.mp hblk).2; omega)

theorem nLive_eq (H : LH s σ q) (init : Bool) (hK : 2 ≤ K) (hIw : 4 * 2 ^ (D + 1) < 2 ^ w) :
    nLive (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) = (idsN s q.addr (jS s)).length := by
  classical
  unfold nLive idsN
  rw [if_pos rfl, len_sort_filter]
  set f := fun i => idv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) i)
  have himg : (Finset.univ.filter fun i => tagv (inA (RLj D K (jS s)) (mAt s σ q init D (D * nL s)) i) = 1).image f =
      (blk D).filter fun b => locN s q.addr b = jS s := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨b, hb, hblk, hloc, -⟩ := input_live H init hK hIw i hi
      simp only [f]; rw [hb]; exact ⟨hblk, hloc⟩
    · rintro ⟨-, hb⟩
      obtain ⟨i, h1, h2⟩ := input_surj H init hIw b hb
      exact ⟨i, h1, h2⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro i hi i' hi' he
  exact input_inj H init hK hIw i i' (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2 he

/-! ### Fullness after the access -/

theorem full_next (hs : Inv s) (hK : 2 ≤ K) (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (k : ℕ) :
    full (stepR s q R1) k ↔ k = jS s ∨ (jS s < k ∧ full s k) := by
  by_cases hA : s.t + 1 = 2 ^ (K - 1)
  · have hj : jS s = K := jOf_top s.t hA
    rw [hj]
    have : full (stepR s q R1) k ↔ k = K := by
      simp only [full, fullB, stepR, if_pos hA, Nat.zero_mod, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        split_ifs at h2 with h3
        · have : 0 < 2 ^ (k - 1) := by positivity
          simp at h2
        · simp at h2; exact h2.1
      · rintro rfl
        refine ⟨by omega, ?_⟩
        rw [if_neg (by omega)]; simp [hA]
    rw [this]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · have := (full_le s k h2).2; omega
  · obtain ⟨h1, h2, h3, h4⟩ := jOf_facts s.t hs.ht hA
    unfold full
    simp only [stepR, if_neg hA]
    have := fullB_succ s.t (s.top || decide (s.t + 1 = 2 ^ (K - 1))) _ h1 h2 h3 h4 k
    rw [this]
    simp only [decide_eq_false hA, Bool.or_false]
    rfl

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.RbPerm =====
section

set_option autoImplicit false

/-! # PerfORAM.RbPerm — U3e (part 3): the element order of the rebuilt level

`gN i`: element index of the record at position `i` of the level array `lev0` built by the
rebuild of level `jS s` (dummy `i` ↦ `M + i`, live block `b` ↦ its index in `idsN s a (jS s)`).
`gE` is a permutation under `AH`; the new hidden permutation of level `jS s` is
`eP σ π = (π.trans gE)⁻¹`. -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt

variable {w N D K : ℕ}

/-- Hypotheses of one access with a rebuild. -/
structure AH (s : St w N D K) (σ : Hid (nn D K)) (q : Req w N) : Prop where
  H : LH s σ q
  hK : 2 ≤ K
  hcap : 2 ^ (D + 1) ≤ D * 2 ^ (K - 1)
  hBw : D * 2 ^ K + 4 * 2 ^ (D + 1) + 8 < 2 ^ w

section
variable (s : St w N D K) (σ : Hid (nn D K)) (q : Req w N) (init : Bool)

abbrev LL : RL := RLj D K (jS s)
noncomputable abbrev mAA : ℕ → Word w := mAt s σ q init D (D * nL s)
noncomputable abbrev MM : ℕ := nLive (LL s) (mAA s σ q init)

noncomputable def gN (i : Fin (LL s).nL) : ℕ :=
  if (i : ℕ) < (LL s).nL - MM s σ q init then MM s σ q init + i
  else (idsN s q.addr (jS s)).idxOf (idv (lev0 (LL s) (mAA s σ q init) i))

noncomputable def gF (i : Fin (LL s).nL) : Fin (LL s).nL :=
  if h : gN s σ q init i < (LL s).nL then ⟨_, h⟩ else i

open Classical in
noncomputable def gE : Equiv.Perm (Fin (LL s).nL) :=
  if h : Function.Bijective (gF s σ q init) then Equiv.ofBijective _ h else 1

/-- The new hidden permutation of level `jS s` (element ↦ slot). -/
noncomputable def eP (π : Equiv.Perm (Fin (LL s).nL)) : Equiv.Perm (Fin (LL s).nL) :=
  (π.trans (gE s σ q init)).symm
end

variable {s : St w N D K} {σ : Hid (nn D K)} {q : Req w N}

theorem AH.hIw (A : AH s σ q) : 4 * 2 ^ (D + 1) < 2 ^ w := by have := A.hBw; omega
theorem AH.hw (A : AH s σ q) : 1 ≤ w := by
  by_contra h; have : w = 0 := by omega
  subst this; have := A.hBw; simp at this
theorem AH.rbIn (A : AH s σ q) (init : Bool) : RbIn (LL s) (mAA s σ q init) (IDB D) :=
  PerfORAM.RbE.rbIn A.H init A.hK A.hcap A.hBw
theorem AH.ok (A : AH s σ q) : (LL s).Ok :=
  RLj_ok D K (jS s) (jS_pos (by have := A.hK; omega) s) (jS_le A.H.hs)
theorem AH.MM_eq (A : AH s σ q) (init : Bool) : MM s σ q init = (idsN s q.addr (jS s)).length :=
  nLive_eq A.H init A.hK A.hIw
theorem AH.MM_le (A : AH s σ q) (init : Bool) : MM s σ q init ≤ (LL s).nL := (A.rbIn init).hm

/-- Positions of the level array: dummies first, then live input records. -/
theorem AH.lev0_pos (A : AH s σ q) (init : Bool) : ∃ τ : Equiv.Perm (Fin (LL s).nA), ∀ i : Fin (LL s).nL,
    ((i : ℕ) < (LL s).nL - MM s σ q init → lev0 (LL s) (mAA s σ q init) i = dummyRec w i) ∧
    ((LL s).nL - MM s σ q init ≤ (i : ℕ) →
      lev0 (LL s) (mAA s σ q init) i = clr0 (inA (LL s) (mAA s σ q init) (τ ⟨(LL s).nA - (LL s).nL + i, by
        have := A.ok.hnL; omega⟩)) ∧
      tagv (inA (LL s) (mAA s σ q init) (τ ⟨(LL s).nA - (LL s).nL + i, by have := A.ok.hnL; omega⟩)) = 1) := by
  obtain ⟨τ, hτ⟩ := pre_level A.hw (LL s) A.ok (mAA s σ q init) (A.MM_le init)
  refine ⟨τ, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := (hτ i).1; unfold lev0; rw [this, if_pos h]
  · have e1 := (hτ i).1; have e2 := (hτ i).2
    refine ⟨?_, e2.resolve_left (by unfold MM at h; omega)⟩
    unfold lev0; rw [e1, if_neg (by unfold MM at h; omega)]

theorem mem_idsN_j (b : ℕ) (hb : b ∈ blk D) (hl : locN s q.addr b = jS s) : b ∈ idsN s q.addr (jS s) := by
  unfold idsN; rw [if_pos rfl, Finset.mem_sort, Finset.mem_filter]; exact ⟨hb, hl⟩

theorem locN_of_mem (b : ℕ) (hb : b ∈ idsN s q.addr (jS s)) : b ∈ blk D ∧ locN s q.addr b = jS s := by
  unfold idsN at hb; rw [if_pos rfl, Finset.mem_sort, Finset.mem_filter] at hb; exact hb

/-- A live position of the level array holds a block moving to level `jS s`. -/
theorem AH.live_pos (A : AH s σ q) (init : Bool) (i : Fin (LL s).nL)
    (hi : (LL s).nL - MM s σ q init ≤ (i : ℕ)) :
    ∃ x : Fin (LL s).nA, lev0 (LL s) (mAA s σ q init) i = clr0 (inA (LL s) (mAA s σ q init) x) ∧
      tagv (inA (LL s) (mAA s σ q init) x) = 1 ∧
      idv (lev0 (LL s) (mAA s σ q init) i) ∈ idsN s q.addr (jS s) ∧
      gN s σ q init i = (idsN s q.addr (jS s)).idxOf (idv (lev0 (LL s) (mAA s σ q init) i)) := by
  obtain ⟨τ, hτ⟩ := A.lev0_pos init
  obtain ⟨e1, e2⟩ := (hτ i).2 hi
  refine ⟨_, e1, e2, ?_, ?_⟩
  · rw [e1, idv_clr0]
    obtain ⟨b, hb, hblk, hl, -⟩ := input_live A.H init A.hK A.hIw _ e2
    rw [hb]; exact mem_idsN_j b hblk hl
  · unfold gN; rw [if_neg (by omega)]

theorem AH.gN_lt (A : AH s σ q) (init : Bool) (i : Fin (LL s).nL) : gN s σ q init i < (LL s).nL := by
  have hM := A.MM_le init
  by_cases hi : (i : ℕ) < (LL s).nL - MM s σ q init
  · unfold gN; rw [if_pos hi]; omega
  · obtain ⟨x, -, -, hmem, hg⟩ := A.live_pos init i (by omega)
    rw [hg]
    have := List.idxOf_lt_length_of_mem hmem
    rw [← A.MM_eq init] at this; omega

theorem AH.gN_inj (A : AH s σ q) (init : Bool) (i i' : Fin (LL s).nL)
    (h : gN s σ q init i = gN s σ q init i') : i = i' := by
  have hM := A.MM_le init
  have hlt : ∀ i : Fin (LL s).nL, (LL s).nL - MM s σ q init ≤ (i : ℕ) → gN s σ q init i < MM s σ q init := by
    intro i hi
    obtain ⟨x, -, -, hmem, hg⟩ := A.live_pos init i hi
    rw [hg, A.MM_eq init]; exact List.idxOf_lt_length_of_mem hmem
  have hd : ∀ i : Fin (LL s).nL, (i : ℕ) < (LL s).nL - MM s σ q init → gN s σ q init i = MM s σ q init + i := by
    intro i hi; unfold gN; rw [if_pos hi]
  apply Fin.ext
  rcases Nat.lt_or_ge (i : ℕ) ((LL s).nL - MM s σ q init) with h1 | h1 <;>
    rcases Nat.lt_or_ge (i' : ℕ) ((LL s).nL - MM s σ q init) with h2 | h2
  · rw [hd i h1, hd i' h2] at h; omega
  · have := hlt i' h2; rw [hd i h1] at h; omega
  · have := hlt i h1; rw [hd i' h2] at h; omega
  · obtain ⟨τ, hτ⟩ := A.lev0_pos init
    obtain ⟨e1, t1⟩ := (hτ i).2 h1
    obtain ⟨e2, t2⟩ := (hτ i').2 h2
    obtain ⟨-, -, -, m1, g1⟩ := A.live_pos init i h1
    obtain ⟨-, -, -, m2, g2⟩ := A.live_pos init i' h2
    rw [g1, g2] at h
    have hb := (List.idxOf_inj m1).mp h
    rw [e1, e2, idv_clr0, idv_clr0] at hb
    have := input_inj A.H init A.hK A.hIw _ _ t1 t2 hb
    have := congrArg Fin.val (τ.injective this)
    simp only at this; omega

theorem AH.gF_bij (A : AH s σ q) (init : Bool) : Function.Bijective (gF s σ q init) := by
  rw [← Finite.injective_iff_bijective]
  intro i i' h
  unfold gF at h
  rw [dif_pos (A.gN_lt init i), dif_pos (A.gN_lt init i')] at h
  exact A.gN_inj init i i' (congrArg Fin.val h)

theorem AH.gE_val (A : AH s σ q) (init : Bool) (i : Fin (LL s).nL) :
    ((gE s σ q init i : Fin (LL s).nL) : ℕ) = gN s σ q init i := by
  unfold gE; rw [dif_pos (A.gF_bij init)]
  simp only [Equiv.ofBijective_apply]
  unfold gF; rw [dif_pos (A.gN_lt init i)]

theorem eP_symm (init : Bool) (π : Equiv.Perm (Fin (LL s).nL)) (p : Fin (LL s).nL) :
    (eP s σ q init π).symm p = gE s σ q init (π p) := by
  unfold eP; simp

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.RbNp =====
section

set_option autoImplicit false

/-! # PerfORAM.RbNp — U3e (part 4): the new hidden state and the pointer update

`newσ = update σ (jS s) (eP π)`; `np_eq`: the pointer the rebuild writes for child `c` equals
`ptrOf` of the next abstract state under `newσ`. -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt

variable {w N D K : ℕ}

section
variable (s : St w N D K) (σ : Hid (nn D K)) (q : Req w N) (init : Bool)

def jF (hj : jS s ≤ K) : Fin (K + 1) := ⟨jS s, by omega⟩

/-- The hidden permutations after the rebuild. -/
noncomputable def newσ (π : Equiv.Perm (Fin (LL s).nL)) : Hid (nn D K) := fun k =>
  if h : (k : ℕ) = jS s then (by
    have e : nn D K k = (LL s).nL := by show D * 2 ^ (k : ℕ) = D * 2 ^ jS s; rw [h]
    exact e ▸ eP s σ q init π) else σ k
end

variable {s : St w N D K} {σ : Hid (nn D K)} {q : Req w N}

theorem newσ_ne (init : Bool) (π : Equiv.Perm (Fin (LL s).nL)) (k : ℕ) (hk : k ≠ jS s) (e : ℕ) :
    slotOf (newσ s σ q init π) k e = slotOf σ k e := by
  unfold slotOf newσ
  split_ifs with h1
  · simp only [dite_false]
  · rfl

theorem newσ_j (init : Bool) (π : Equiv.Perm (Fin (LL s).nL)) (hj : jS s ≤ K) (e : ℕ)
    (he : e < (LL s).nL) :
    slotOf (newσ s σ q init π) (jS s) e = (eP s σ q init π ⟨e, he⟩ : ℕ) := by
  unfold slotOf newσ
  rw [dif_pos ⟨by omega, he⟩]
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem newσ_elem_j (init : Bool) (π : Equiv.Perm (Fin (LL s).nL)) (hj : jS s ≤ K) (p : ℕ)
    (hp : p < (LL s).nL) :
    elemOf (newσ s σ q init π) (jS s) p = ((eP s σ q init π).symm ⟨p, hp⟩ : ℕ) := by
  unfold elemOf newσ
  rw [dif_pos ⟨by omega, hp⟩]
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem newσ_elem_ne (init : Bool) (π : Equiv.Perm (Fin (LL s).nL)) (k : ℕ) (hk : k ≠ jS s) (p : ℕ) :
    elemOf (newσ s σ q init π) k p = elemOf σ k p := by
  unfold elemOf newσ
  split_ifs with h1
  · simp only [dite_false]
  · rfl

/-- `locN` is `jS s` or a level `> jS s` (below `K`) where the block already sat, or `0`. -/
theorem locN_cases (hs : Inv s) (c : ℕ) (hc : locN s q.addr c ≠ jS s) :
    locN s q.addr c = s.loc c ∧ (s.loc c = 0 ∨ (jS s < s.loc c ∧ jS s ≠ K)) := by
  unfold locN at hc ⊢
  split_ifs at hc ⊢ with h
  · exact absurd rfl hc
  · push Not at h
    refine ⟨rfl, ?_⟩
    by_cases h0 : s.loc c = 0
    · exact Or.inl h0
    · have := h.2 h0; right; omega

theorem ptrOf_next_ne (A : AH s σ q) (init : Bool) (π : Equiv.Perm (Fin (LL s).nL))
    (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (c : ℕ) (hc : locN s q.addr c ≠ jS s) :
    ptrOf (stepR s q R1) (newσ s σ q init π) c = ptrOf s σ c := by
  obtain ⟨h1, h2⟩ := locN_cases A.H.hs c hc
  unfold ptrOf
  show (if locN s q.addr c = 0 then (0, 0) else (locN s q.addr c,
    slotOf (newσ s σ q init π) (locN s q.addr c) ((idsN s q.addr (locN s q.addr c)).idxOf c))) = _
  rw [h1]
  rcases h2 with h0 | ⟨hl, hK⟩
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg (by omega), if_neg (by omega), newσ_ne init π _ (by omega)]
    congr 3
    unfold idsN; rw [if_neg (by omega), if_neg (by omega)]

theorem ptrOf_next_j (A : AH s σ q) (init : Bool) (π : Equiv.Perm (Fin (LL s).nL))
    (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (c : ℕ) (hc : locN s q.addr c = jS s)
    (hlt : (idsN s q.addr (jS s)).idxOf c < (LL s).nL) :
    ptrOf (stepR s q R1) (newσ s σ q init π) c =
      (jS s, (eP s σ q init π ⟨(idsN s q.addr (jS s)).idxOf c, hlt⟩ : ℕ)) := by
  have hj1 := jS_pos (by have := A.hK; omega) s
  unfold ptrOf
  show (if locN s q.addr c = 0 then (0, 0) else (locN s q.addr c,
    slotOf (newσ s σ q init π) (locN s q.addr c) ((idsN s q.addr (locN s q.addr c)).idxOf c))) = _
  rw [hc, if_neg (by omega), newσ_j init π (jS_le A.H.hs) _ hlt]

/-- Pointer update of the rebuild = pointer of the next state. -/
theorem np_eq (A : AH s σ q) (init : Bool) (π : Equiv.Perm (Fin (LL s).nL))
    (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (c : ℕ) :
    np (LL s) (mπ (LL s) (mAA s σ q init) π) (c / 2) (c % 2) (wN w (ptrOf s σ c).1, wN w (ptrOf s σ c).2) =
      (wN w (ptrOf (stepR s q R1) (newσ s σ q init π) c).1,
        wN w (ptrOf (stepR s q R1) (newσ s σ q init π) c).2) := by
  have PH := postH_of (LL s) A.ok (mAA s σ q init) (IDB D) (A.rbIn init) π
  have hc2 : 2 * (c / 2) + c % 2 = c := Nat.div_add_mod c 2
  have h2 : 2 < 2 ^ w := by have := A.hIw; have := Nat.one_le_two_pow (n := D + 1); omega
  by_cases hc : locN s q.addr c = jS s
  · have hmem : c ∈ idsN s q.addr (jS s) := by
      by_cases hp : onPathB D q.addr c = true
      · obtain ⟨d, hd, rfl⟩ := (onPathB_iff _ _).mp hp
        exact mem_idsN_j _ (pid_mem_blk _ _ A.H.ha hd) hc
      · rw [Bool.not_eq_true] at hp
        have h0 : s.loc c ≠ 0 := by
          intro h0; unfold locN at hc; rw [if_neg (by rw [hp, h0]; simp)] at hc
          have := jS_pos (by have := A.hK; omega) s; omega
        exact mem_idsN_j _ (A.H.hs.hloc c h0).1 hc
    have hlt' : (idsN s q.addr (jS s)).idxOf c < MM s σ q init := by
      rw [A.MM_eq init]; exact List.idxOf_lt_length_of_mem hmem
    have hlt : (idsN s q.addr (jS s)).idxOf c < (LL s).nL := by have := A.MM_le init; omega
    rw [ptrOf_next_j A init π R1 c hc hlt]
    set q0 := eP s σ q init π ⟨_, hlt⟩ with hq0
    have hgi : gE s σ q init (π q0) = ⟨_, hlt⟩ := by
      rw [hq0, ← eP_symm]; simp
    have hgv := A.gE_val init (π q0)
    rw [hgi] at hgv
    have hlive : (LL s).nL - MM s σ q init ≤ ((π q0 : Fin (LL s).nL) : ℕ) := by
      by_contra hcon; push Not at hcon
      unfold gN at hgv; rw [if_pos hcon] at hgv; simp only at hgv; omega
    obtain ⟨x, e1, t1, m1, g1⟩ := A.live_pos init (π q0) hlive
    rw [g1] at hgv; simp only at hgv
    have hid := (List.idxOf_inj m1).mp hgv.symm
    rw [PH.np_of (c / 2) (c % 2) _ q0 ⟨by rw [levOf_mπ, tagv_clr0, e1, tagv_clr0]; exact t1,
      by rw [levOf_mπ, idv_clr0, hc2]; exact hid⟩]
    rfl
  · rw [ptrOf_next_ne A init π R1 c hc]
    unfold np
    rw [dif_neg]
    rintro ⟨q0, ht, hid⟩
    rw [hc2] at hid
    rw [levOf_mπ, tagv_clr0] at ht
    rw [levOf_mπ, idv_clr0] at hid
    by_cases hd : ((π q0 : Fin (LL s).nL) : ℕ) < (LL s).nL - MM s σ q init
    · obtain ⟨τ, hτ⟩ := A.lev0_pos init
      rw [(hτ (π q0)).1 hd, tagv_dummy h2] at ht; omega
    · obtain ⟨x, -, -, m1, -⟩ := A.live_pos init (π q0) (by omega)
      rw [hid] at m1
      exact hc (locN_of_mem c m1).2

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.RbLev =====
section

set_option autoImplicit false

/-! # PerfORAM.RbLev — U3e (part 5): the records of the rebuilt level

`GoodRec`: an input record of block `b` carries tag `1`, id `b`, the old child pointers and the
data of `b` in the next state. Every live input record is good (`inA_good`), and the rebuild turns a
good record into `liveRec` of the next state (`finRec_good`). -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt

variable {w N D K : ℕ} {s : St w N D K} {σ : Hid (nn D K)} {q : Req w N}

/-- Record of block `b` with old pointers and next-state data. -/
def GoodRec (s : St w N D K) (σ : Hid (nn D K)) (q : Req w N) (R1 : Finset (Fin (K + 1) × ℕ × ℕ))
    (b : ℕ) (r : R72 w) : Prop :=
  r 1 = wN w 1 ∧ r 2 = wN w b ∧
    r 3 = wN w (ptrOf s σ (2 * b)).1 ∧ r 4 = wN w (ptrOf s σ (2 * b)).2 ∧
    r 5 = wN w (ptrOf s σ (2 * b + 1)).1 ∧ r 6 = wN w (ptrOf s σ (2 * b + 1)).2 ∧
    ∀ o : Fin sR, 8 ≤ o.val → r o = datW (stepR s q R1) b (o.val - 8)

theorem datW_next (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (b i : ℕ) (hi : i < 64) :
    datW (stepR s q R1) b i =
      if q.isWrite = true ∧ b = leaf D q.addr ∧ i = (q.addr : ℕ) % 64 then q.data else datW s b i := by
  unfold datW
  simp only [stepR]
  have hleaf : leaf D q.addr = 2 ^ D + (q.addr : ℕ) / 64 := rfl
  by_cases hw : q.isWrite = true
  · rw [if_pos hw]
    by_cases hc : b = leaf D q.addr ∧ i = (q.addr : ℕ) % 64
    · rw [if_pos ⟨hw, hc⟩]
      have h1 : 2 ^ D ≤ b ∧ 64 * (b - 2 ^ D) + i < N := by
        have := q.addr.2; rw [hc.1, hleaf, hc.2]; constructor <;> omega
      rw [dif_pos h1]
      have : (⟨64 * (b - 2 ^ D) + i, h1.2⟩ : Fin N) = q.addr := by
        apply Fin.ext; simp only; rw [hc.1, hleaf, hc.2]; omega
      rw [this, Function.update_self]
    · rw [if_neg (fun h => hc h.2)]
      split_ifs with h1
      · rw [Function.update_of_ne]
        intro he; apply hc
        have := congrArg Fin.val he; simp only at this
        rw [hleaf]; constructor <;> omega
      · rfl
  · rw [if_neg hw, if_neg (fun h => hw h.1)]
    try simp [hw]

theorem datW_free (H : LH s σ q) (b i : ℕ) (hi : i < 64) (h0 : s.loc b = 0) : datW s b i = z w := by
  unfold datW
  split_ifs with h1
  · by_contra hne
    have := H.hdI _ hne
    apply this
    have : leaf D (⟨64 * (b - 2 ^ D) + i, h1.2⟩ : Fin N) = b := by
      unfold leaf; simp only; omega
    rw [this]; exact h0
  · rfl

theorem pid_zero (a : ℕ) : pid D a 0 = leaf D a := by unfold pid; simp

theorem good_level (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (b p : ℕ) (hpath : onPathB D q.addr b = false)
    (hD : 1 ≤ D) : GoodRec s σ q R1 b (liveRec s σ b p) := by
  refine ⟨by simp [liveRec, sR], by simp [liveRec, sR], by simp [liveRec, sR], by simp [liveRec, sR],
    by simp [liveRec, sR], by simp [liveRec, sR], fun o ho => ?_⟩
  rw [datW_next R1 b _ (by have := o.2; simp only [sR] at this; omega)]
  rw [if_neg]
  · unfold liveRec
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos ho]
  · rintro ⟨-, hb, -⟩
    have : onPathB D q.addr b = true := (onPathB_iff _ _).mpr ⟨0, hD, by rw [pid_zero, hb]⟩
    rw [this] at hpath; exact absurd hpath (by decide)

theorem good_unit (H : LH s σ q) (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (d : ℕ) (hd : d < D) :
    GoodRec s σ q R1 (pid D q.addr d) (fun x : Fin sR => uRec s σ q d x) := by
  have hb2 : 2 ≤ pid D q.addr d := (Finset.mem_Ico.mp (pid_mem_blk (D := D) q.addr d H.ha hd)).1
  obtain ⟨t1, t2⟩ := uRec_tag (s := s) (σ := σ) (q := q) d
  have u : ∀ o : ℕ, o < 8 → uRec s σ q d o = fdRec s σ (pid D q.addr d) ⟨o % 72, Nat.mod_lt _ (by norm_num)⟩ := by
    intro o ho; unfold uRec; rw [if_neg (by omega)]
  obtain ⟨f3, f4⟩ := fd_ptr H (pid D q.addr d) 0 hb2 (by norm_num)
  obtain ⟨f5, f6⟩ := fd_ptr H (pid D q.addr d) 1 hb2 (by norm_num)
  refine ⟨t1, t2, ?_, ?_, ?_, ?_, fun o ho => ?_⟩
  · show uRec s σ q d 3 = _; rw [u 3 (by norm_num)]; exact f3
  · show uRec s σ q d 4 = _; rw [u 4 (by norm_num)]; exact f4
  · show uRec s σ q d 5 = _; rw [u 5 (by norm_num)]; exact f5
  · show uRec s σ q d 6 = _; rw [u 6 (by norm_num)]; exact f6
  · have ho72 := o.2; simp only [sR] at ho72
    show uRec s σ q d o = _
    rw [datW_next R1 _ _ (by omega)]
    have hleaf : pid D q.addr d = leaf D q.addr ↔ d = 0 := by
      constructor
      · intro h; rw [← pid_zero] at h; exact pid_inj (D := D) q.addr _ _ H.ha (by omega) (by omega) h
      · rintro rfl; exact pid_zero _
    unfold uRec
    by_cases hc : d = 0 ∧ q.isWrite = true ∧ (o : ℕ) = 8 + (q.addr : ℕ) % 64
    · rw [if_pos hc, if_pos ⟨hc.2.1, hleaf.mpr hc.1, by omega⟩]
    · rw [if_neg hc, if_neg (fun h => hc ⟨hleaf.mp h.2.1, h.1, by omega⟩)]
      have hom : (o : ℕ) % 72 = o := Nat.mod_eq_of_lt ho72
      unfold fdRec
      split_ifs with hl
      · simp only [liveRec, hom]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos ho]
      · push Not at hl
        rw [datW_free H _ _ (by omega) hl]
        simp only [frRec, hom]
        rw [if_neg (by omega), if_neg (by omega)]

open Classical in
/-- Every live input record is a good record of the block it names. -/
theorem inA_good (A : AH s σ q) (init : Bool) (R1 : Finset (Fin (K + 1) × ℕ × ℕ))
    (x : Fin (LL s).nA) (ht : tagv (inA (LL s) (mAA s σ q init) x) = 1) :
    GoodRec s σ q R1 (idv (inA (LL s) (mAA s σ q init) x)) (inA (LL s) (mAA s σ q init) x) := by
  have H := A.H
  have h3 : 3 < 2 ^ w := by have := A.hIw; have := Nat.one_le_two_pow (n := D + 1); omega
  have hi := x.2
  by_cases hiD : (x : ℕ) < D
  · have hrec : inA (LL s) (mAA s σ q init) x = fun y : Fin sR => uRec s σ q x y := by
      funext y
      show mAt s σ q init D (D * nL s) (Ub + 72 * (x : ℕ) + y) = _
      exact mA_unit H init _ x y hiD y.2
    obtain ⟨-, t2⟩ := uRec_tag (s := s) (σ := σ) (q := q) x
    have hid : idv (inA (LL s) (mAA s σ q init) x) = pid D q.addr x := by
      rw [hrec]; unfold idv; show (uRec s σ q x 2).val = _
      rw [t2]; exact wN_val (by have := pid_lt H x hiD; have := A.hIw; omega)
    rw [hid, hrec]; exact good_unit H R1 x hiD
  · push Not at hiD
    obtain ⟨k, p, hk1, hkj, hp, hip⟩ := lev_decomp H.hD (jS s) x hiD (by simpa [RLj] using hi)
    have hkK : k ≤ K := by have := jS_le H.hs; omega
    have hrec : inA (LL s) (mAA s σ q init) x =
        fun y : Fin sR => mAt s σ q init D (D * nL s) (lvB D k + 72 * p + y) := by
      funext y; show mAt s σ q init D (D * nL s) (Ub + 72 * (x : ℕ) + y) = _
      rw [hip]; congr 1; unfold lvB; ring
    rw [hrec] at ht ⊢
    obtain ⟨b, hb, hloc, hpath, -, -⟩ := lev_live H init k p hk1 hkK hp h3 ht
    rw [hb]
    have hblk := (H.hs.hloc b (by omega)).1
    have hid : idv (liveRec s σ b p) = b := (liveRec_tag h3 b p (by have := (Finset.mem_Ico.mp hblk).2; have := A.hIw; omega)).2
    rw [hid]; exact good_level R1 b p hpath H.hD

/-- The rebuild turns a good record of a block into its live record in the next state. -/
theorem finRec_good (A : AH s σ q) (init : Bool) (π : Equiv.Perm (Fin (LL s).nL))
    (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (b p : ℕ) (hb : b < 2 ^ w) (r : R72 w) (hr : GoodRec s σ q R1 b r) :
    finRec (LL s) (mπ (LL s) (mAA s σ q init) π) r (wN w p) =
      liveRec (stepR s q R1) (newσ s σ q init π) b p := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r8⟩ := hr
  have h1 : 1 < 2 ^ w := by have := A.hIw; have := Nat.one_le_two_pow (n := D + 1); omega
  have ht : tagv r = 1 := by unfold tagv; rw [r1]; exact wN_val h1
  have hi : idv r = b := by unfold idv; rw [r2]; exact wN_val hb
  have n0 := np_eq A init π R1 (2 * b)
  have n1 := np_eq A init π R1 (2 * b + 1)
  rw [show 2 * b / 2 = b by omega, show 2 * b % 2 = 0 by omega] at n0
  rw [show (2 * b + 1) / 2 = b by omega, show (2 * b + 1) % 2 = 1 by omega] at n1
  funext o
  unfold finRec ptr
  rw [if_pos ht, if_pos ht, hi, r3, r4, r5, r6, n0, n1]
  unfold liveRec
  have ho := o.2; simp only [sR] at ho
  by_cases e0 : o.val = 0
  · rw [if_pos e0]; simp [e0]
  rw [if_neg e0]
  by_cases e3 : o.val = 3
  · simp [e3]
  by_cases e4 : o.val = 4
  · simp [e4]
  by_cases e5 : o.val = 5
  · simp [e5]
  by_cases e6 : o.val = 6
  · simp [e6]
  by_cases e7 : o.val = 7
  · simp [e7]
  rw [if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7]
  by_cases e1 : o.val = 1
  · have : o = 1 := Fin.ext e1
    subst this; simp [r1, sR]
  by_cases e2 : o.val = 2
  · have : o = 2 := Fin.ext e2
    subst this; simp [r2, sR]
  rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7, if_pos (by omega)]
  exact r8 o (by omega)

theorem finRec_clr0 (L : RL) (m : ℕ → Word w) (r : R72 w) (w7 : Word w) :
    finRec L m (clr0 r) w7 = finRec L m r w7 := by
  apply finRec_congr
  intro k hk _
  unfold clr0; rw [Function.update_of_ne hk]

open Classical in
/-- Slot `p` of the rebuilt level `jS s`. -/
theorem lev_j (A : AH s σ q) (init : Bool) (π : Equiv.Perm (Fin (LL s).nL))
    (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (p : Fin (LL s).nL) :
    levF (LL s) (mπ (LL s) (mAA s σ q init) π) p = slotRec (stepR s q R1) (newσ s σ q init π) (jS s) p := by
  have hjK := jS_le A.H.hs
  have h3 : 3 < 2 ^ w := by have := A.hIw; have := Nat.one_le_two_pow (n := D + 1); omega
  unfold levF slotRec
  rw [levOf_mπ, finRec_clr0]
  have hnr : ¬ revd (stepR s q R1) (jS s) p := by
    rintro ⟨x, hx, hxk, -⟩
    have := (Finset.mem_filter.mp hx).2; omega
  rw [if_neg hnr, newσ_elem_j init π hjK p p.2, eP_symm, A.gE_val init]
  simp only [Fin.eta]
  rw [show (stepR s q R1).ids (jS s) = idsN s q.addr (jS s) from rfl]
  have hM := A.MM_le init
  have hMe := A.MM_eq init
  by_cases hd : ((π p : Fin (LL s).nL) : ℕ) < (LL s).nL - MM s σ q init
  · obtain ⟨τ, hτ⟩ := A.lev0_pos init
    rw [(hτ (π p)).1 hd]
    have hg : gN s σ q init (π p) = MM s σ q init + (π p : ℕ) := by unfold gN; rw [if_pos hd]
    show _ = (if gN s σ q init (π p) < (idsN s q.addr (jS s)).length then _ else _)
    rw [hg, ← hMe, if_neg (by omega), show MM s σ q init + (π p : ℕ) - MM s σ q init = π p by omega]
    funext o
    unfold finRec ptr dummyRec dumRec
    have htag : tagv (dummyRec w (π p : ℕ)) ≠ 1 := by
      rw [tagv_dummy (by omega)]; omega
    unfold dummyRec at htag
    rw [if_neg htag, if_neg htag]
    by_cases e0 : o.val = 0
    · simp [e0]
    by_cases e1 : o.val = 1
    · have : o = 1 := Fin.ext e1
      subst this; simp [sR]
    by_cases e2 : o.val = 2
    · have : o = 2 := Fin.ext e2
      subst this; simp [sR]
    by_cases e7 : o.val = 7
    · have : o = 7 := Fin.ext e7
      subst this; simp [sR]
    simp [e0, e1, e2, e7, sR]
  · obtain ⟨x, e1, t1, m1, g1⟩ := A.live_pos init (π p) (by omega)
    rw [g1]
    have hlt := List.idxOf_lt_length_of_mem m1
    show _ = (if (idsN s q.addr (jS s)).idxOf _ < (idsN s q.addr (jS s)).length then _ else _)
    rw [if_pos hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_idxOf hlt, e1, finRec_clr0, idv_clr0]
    have hb : idv (inA (LL s) (mAA s σ q init) x) < 2 ^ w := by
      have h1 := (locN_of_mem _ m1).1
      rw [e1, idv_clr0] at h1
      have := (Finset.mem_Ico.mp h1).2; have := A.hIw; omega
    exact finRec_good A init π R1 _ p hb _ (inA_good A init R1 x t1)

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.RbMem =====
section

set_option autoImplicit false

/-! # PerfORAM.RbMem — U3e (part 6): levels and DP tables above the rebuilt level

`R1` is the reveal set of the access (`hR1`). Levels `k > jS s` keep their records, except that the
probed slots are consumed, which the next state records as revealed. -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt

variable {w N D K : ℕ} {s : St w N D K} {σ : Hid (nn D K)} {q : Req w N}

/-- `R1` is the reveal set after the probes of the access. -/
def IsR1 (s : St w N D K) (σ : Hid (nn D K)) (q : Req w N) (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) : Prop :=
  ∀ x, x ∈ R1 ↔ x ∈ s.R ∨ ∃ i : Fin (Abs.r s), (kk s i, ee s q.addr i, revS s σ q i) = x

theorem pid_D (a : ℕ) (ha : a / 64 < 2 ^ D) : pid D a D = 1 := by
  have := pid_bounds (D := D) a D ha le_rfl
  simp at this; omega

/-- A child of an off-path block is off the path. -/
theorem child_off (H : LH s σ q) (b c : ℕ) (hb2 : 2 ≤ b) (hc : c / 2 = b)
    (hpath : onPathB D q.addr b = false) : onPathB D q.addr c = false := by
  by_contra hcon
  rw [Bool.not_eq_false] at hcon
  obtain ⟨d, hd, rfl⟩ := (onPathB_iff _ _).mp hcon
  rw [← pid_succ] at hc
  by_cases hd1 : d + 1 < D
  · have : onPathB D q.addr b = true := (onPathB_iff _ _).mpr ⟨d + 1, hd1, hc⟩
    rw [this] at hpath; exact absurd hpath (by decide)
  · have : d + 1 = D := by omega
    rw [this, pid_D _ H.ha] at hc; omega

theorem liveRec_next (A : AH s σ q) (init : Bool) (π : Equiv.Perm (Fin (LL s).nL))
    (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (b p : ℕ) (hb2 : 2 ≤ b) (hpath : onPathB D q.addr b = false)
    (hk : jS s < s.loc b) :
    liveRec s σ b p = liveRec (stepR s q R1) (newσ s σ q init π) b p := by
  have H := A.H
  have hbK := (H.hs.hloc b (by omega)).2.1
  have hc : ∀ β, β < 2 → locN s q.addr (2 * b + β) ≠ jS s := by
    intro β hβ
    have hoff := child_off H b (2 * b + β) hb2 (by omega) hpath
    have hj1 := jS_pos (by have := A.hK; omega) s
    unfold locN
    rw [if_neg]
    · intro h
      by_cases h0 : s.loc (2 * b + β) = 0
      · omega
      · have := (H.hs.hclos _ h0 (by omega)).2
        rw [show (2 * b + β) / 2 = b by omega] at this; omega
    · rintro (h | ⟨h0, h1⟩)
      · rw [hoff] at h; exact absurd h (by decide)
      · have := (H.hs.hclos _ h0 (by omega)).2
        rw [show (2 * b + β) / 2 = b by omega] at this; omega
  have p0 := ptrOf_next_ne A init π R1 (2 * b) (by simpa using hc 0 (by norm_num))
  have p1 := ptrOf_next_ne A init π R1 (2 * b + 1) (hc 1 (by norm_num))
  funext o
  unfold liveRec
  rw [p0, p1]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> try rfl
  rw [datW_next R1 b _ (by have := o.2; simp only [sR] at this; omega), if_neg]
  rintro ⟨-, hb, -⟩
  have : onPathB D q.addr b = true := (onPathB_iff _ _).mpr ⟨0, H.hD, by rw [pid_zero, hb]⟩
  rw [this] at hpath; exact absurd hpath (by decide)

theorem revd_next (A : AH s σ q) (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (hR1 : IsR1 s σ q R1) (k p : ℕ)
    (hjk : jS s < k) : revd (stepR s q R1) k p ↔ revd s k p ∨ Probed s σ q k p := by
  constructor
  · rintro ⟨x, hx, hxk, hxp⟩
    have hx1 := (Finset.mem_filter.mp hx).1
    rcases (hR1 x).mp hx1 with h | ⟨i, rfl⟩
    · exact Or.inl ⟨x, h, hxk, hxp⟩
    · right; refine ⟨i, i.2, ?_, hxp⟩
      simp only at hxk; rw [kk_val] at hxk; exact hxk
  · rintro (⟨x, hx, hxk, hxp⟩ | ⟨n, hn, hkn, hp⟩)
    · exact ⟨x, Finset.mem_filter.mpr ⟨(hR1 x).mpr (Or.inl hx), by show jS s < x.1.val; omega⟩, hxk, hxp⟩
    · refine ⟨(kk s ⟨n, hn⟩, ee s q.addr ⟨n, hn⟩, revS s σ q n), Finset.mem_filter.mpr
        ⟨(hR1 _).mpr (Or.inr ⟨⟨n, hn⟩, rfl⟩), ?_⟩, ?_, hp⟩
      · show jS s < (kk s ⟨n, hn⟩).val; rw [kk_val]; show jS s < kN s n; omega
      · show (kk s ⟨n, hn⟩).val = k; rw [kk_val]; exact hkn

open Classical in
/-- A record of a level above the rebuilt one. -/
theorem slot_gt (A : AH s σ q) (init : Bool) (π : Equiv.Perm (Fin (LL s).nL))
    (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (hR1 : IsR1 s σ q R1) (k p o : ℕ) (hjk : jS s < k) (hkK : k ≤ K)
    (hp : p < D * 2 ^ k) (ho : o < 72) :
    mAA s σ q init (lvB D k + 72 * p + o) =
      encM (stepR s q R1) true (newσ s σ q init π) (lvB D k + 72 * p + o) := by
  have H := A.H
  have hk1 : 1 ≤ k := by have := jS_pos (by have := A.hK; omega) s; omega
  show mAt s σ q init D (D * nL s) _ = _
  rw [mA_lev H init k p o hk1 hkK hp ho, encM_lv _ true _ H.hD k p o hk1 hkK hp ho]
  have hfull : full (stepR s q R1) k ↔ full s k := by
    rw [full_next H.hs A.hK R1 k]
    constructor
    · rintro (h | ⟨-, h⟩)
      · omega
      · exact h
    · intro h; exact Or.inr ⟨hjk, h⟩
  have hrv := revd_next A R1 hR1 k p hjk
  by_cases hP : Probed s σ q k p
  · obtain ⟨n, hn, hkn, hpn⟩ := hP
    have hf : full s k := by rw [← hkn]; exact kN_full s ⟨n, hn⟩
    rw [if_pos ⟨n, hn, hkn, hpn⟩, if_pos (hfull.mpr hf)]
    unfold slotRec
    rw [if_pos (hrv.mpr (Or.inr ⟨n, hn, hkn, hpn⟩))]
    unfold conRec
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [if_neg hP]
  by_cases hf : full s k
  · rw [if_pos hf, if_pos (hfull.mpr hf)]
    unfold slotRec
    by_cases hr : revd s k p
    · rw [if_pos hr, if_pos (hrv.mpr (Or.inl hr))]
    rw [if_neg hr, if_neg (fun h => (hrv.mp h).elim hr hP), newσ_elem_ne init π k (by omega)]
    have hids : (stepR s q R1).ids k = s.ids k := by
      show idsN s q.addr k = _
      unfold idsN
      have : jS s ≠ K := by omega
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hids]
    by_cases he : elemOf σ k p < (s.ids k).length
    · rw [if_pos he, if_pos he]
      set e := elemOf σ k p with hedef
      set b := (s.ids k).getD e 0 with hb
      have hbget : b = (s.ids k)[e]'he := by
        rw [hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]; rfl
      have hpe : p = slotOf σ k e := (slotOf_elemOf k p hkK hp).symm
      have hloc : s.loc b = k := by
        by_contra hne
        obtain ⟨x, hx, hxk, hxe⟩ := H.hu k hf e he (by rw [← hbget]; exact hne)
        apply hr
        refine ⟨x, hx, hxk, ?_⟩
        obtain ⟨hxl, hxs⟩ := (Glue.mem_consR (nn D K)).mp H.hσ x hx
        rw [sigma_val, hxk, hxe] at hxs
        rw [hpe, hxs]
      have hidx : (s.ids k).idxOf b = e := by
        rw [hbget]; exact (H.hs.hnodup k).idxOf_getElem e he
      have hpath : onPathB D q.addr b = false := by
        by_contra hpath
        rw [Bool.not_eq_false] at hpath
        obtain ⟨d, hd, hpd⟩ := (onPathB_iff _ _).mp hpath
        obtain ⟨i, hi1, hi2⟩ := exists_probe s k hf hkK d hd
        apply hP
        refine ⟨i, i.2, hi2, ?_⟩
        unfold revS eeN
        have hb' : pid D q.addr (D - 1 - Abs.jd s i) = b := by
          rw [hi1, show D - 1 - (D - 1 - d) = d by omega, hpd]
        rw [hb', hi2, if_pos hloc, hidx, ← hpe]
      have hb2 : 2 ≤ b := (Finset.mem_Ico.mp (H.hs.hloc b (by omega)).1).1
      rw [liveRec_next A init π R1 b p hb2 hpath (by omega)]
    · rw [if_neg he, if_neg he]
  · rw [if_neg hf, if_neg (fun h => hf (hfull.mp h))]

theorem AH.hA (A : AH s σ q) : (LL s).nA ≤ (LL s).nW := by
  show D * (2 ^ (jS s + 1) - 1) ≤ 2 * (D * 2 ^ jS s) + 1
  have h2 : 2 ^ (jS s + 1) = 2 * 2 ^ jS s := by rw [pow_succ]; ring
  rw [h2]
  calc D * (2 * 2 ^ jS s - 1) ≤ D * (2 * 2 ^ jS s) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2 * (D * 2 ^ jS s) := by ring
    _ ≤ _ := by omega

/-- The root record after the rebuild. -/
theorem root_eq (A : AH s σ q) (init : Bool) (hinit : init = false → s = s0 w N D K)
    (π : Equiv.Perm (Fin (LL s).nL)) (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (o : ℕ) (ho : o < 72) :
    outF (LL s) (mAA s σ q init) π (Rt + o) = encM (stepR s q R1) true (newσ s σ q init π) (Rt + o) := by
  have H := A.H
  have h1 : 1 < 2 ^ w := by have := A.hIw; have := Nat.one_le_two_pow (n := D + 1); omega
  have e := outF_root (LL s) A.ok A.hA (mAA s σ q init) π ⟨o, ho⟩
  simp only at e
  rw [show (LL s).Rt = Rt from rfl] at e
  rw [e, encM_root _ true _ o ho, if_pos rfl]
  unfold rootF
  rw [rootOf_mπ _ A.ok]
  set r := rootOf (LL s) (mAA s σ q init) with hr
  have rv : ∀ k : Fin sR, r k = mAt s σ q init D (D * nL s) (Rt + k) := fun k => rfl
  have r1 : r 1 = wN w 1 := by
    rw [rv, show ((1 : Fin sR) : ℕ) = 1 from rfl]; unfold mAt; rw [if_pos (Or.inl rfl)]
  have r2 : r 2 = wN w 1 := by
    rw [rv, show ((2 : Fin sR) : ℕ) = 2 from rfl]; unfold mAt; rw [if_pos (Or.inr rfl)]
  have rlow : ∀ k : Fin sR, (k : ℕ) ≠ 1 → (k : ℕ) ≠ 2 →
      r k = if init then rootRec s σ ⟨k, k.2⟩ else z w := by
    intro k k1 k2
    rw [rv, mAt_low H init _ _ _ (by have := k.2; unfold Rt Ub; simp only [sR] at this; omega)
      (by unfold Rt; omega), encM_root _ _ _ _ k.2]
  have rz : ∀ k : Fin sR, (k : ℕ) ≠ 1 → (k : ℕ) ≠ 2 → (k : ℕ) ≠ 3 → (k : ℕ) ≠ 4 → (k : ℕ) ≠ 5 →
      (k : ℕ) ≠ 6 → r k = z w := by
    intro k k1 k2 k3 k4 k5 k6
    rw [rlow k k1 k2]
    split_ifs
    · unfold rootRec; simp only [Fin.isValue]; rw [if_neg k1, if_neg k2, if_neg k3, if_neg k4, if_neg k5, if_neg k6]
    · rfl
  obtain ⟨p3, p4⟩ := root_ptr H init hinit 0 (by norm_num)
  obtain ⟨p5, p6⟩ := root_ptr H init hinit 1 (by norm_num)
  have r3 : r 3 = wN w (ptrOf s σ 2).1 := by rw [rlow 3 (by decide) (by decide)]; exact p3
  have r4 : r 4 = wN w (ptrOf s σ 2).2 := by rw [rlow 4 (by decide) (by decide)]; exact p4
  have r5 : r 5 = wN w (ptrOf s σ 3).1 := by rw [rlow 5 (by decide) (by decide)]; exact p5
  have r6 : r 6 = wN w (ptrOf s σ 3).2 := by rw [rlow 6 (by decide) (by decide)]; exact p6
  have ht : tagv r = 1 := by unfold tagv; rw [r1]; exact wN_val h1
  have hi : idv r = 1 := by unfold idv; rw [r2]; exact wN_val h1
  have n0 := np_eq A init π R1 2
  have n1 := np_eq A init π R1 3
  simp only [show (2 : ℕ) / 2 = 1 from rfl, show (2 : ℕ) % 2 = 0 from rfl] at n0
  simp only [show (3 : ℕ) / 2 = 1 from rfl, show (3 : ℕ) % 2 = 1 from rfl] at n1
  unfold finRec ptr
  rw [if_pos ht, if_pos ht, hi, r3, r4, r5, r6, n0, n1]
  unfold rootRec
  simp only [Fin.isValue]
  by_cases e0 : o = 0
  · subst e0; simp
  by_cases e1 : o = 1
  · subst e1; simp [r1]
  by_cases e2 : o = 2
  · subst e2; simp; exact r2
  by_cases e3 : o = 3
  · subst e3; simp
  by_cases e4 : o = 4
  · subst e4; simp
  by_cases e5 : o = 5
  · subst e5; simp
  by_cases e6 : o = 6
  · subst e6; simp
  by_cases e7 : o = 7
  · subst e7; simp only [show ((7 : Fin sR) : ℕ) = 7 from rfl]
    rw [rz 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp
  rw [if_neg e0, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7, if_neg e1, if_neg e2, if_neg e3,
    if_neg e4, if_neg e5, if_neg e6]
  exact rz ⟨o, ho⟩ e1 e2 e3 e4 e5 e6

theorem mA_out (H : LH s σ q) (init : Bool) (u n a : ℕ) (ha : lvB D (K + 1) ≤ a) :
    mAt s σ q init u n a = encM s init σ a := by
  have h1 := lvB_mono (D := D) (show 1 ≤ K + 1 by omega)
  have h3 := lvB_one (D := D)
  unfold mAt
  rw [if_neg (by unfold Rt; unfold Ub at h3; omega), if_neg (by omega), if_neg]
  rintro ⟨i, -, -, hr⟩
  have := (slB_le (s := s) (σ := σ) (q := q) H.hD i).2
  omega

theorem lv_dec (hD : 1 ≤ D) (a : ℕ) (h1 : lvB D 1 ≤ a) (h2 : a < lvB D (K + 1)) :
    ∃ k p o, 1 ≤ k ∧ k ≤ K ∧ p < D * 2 ^ k ∧ o < 72 ∧ a = lvB D k + 72 * p + o := by
  have h3 := lvB_one (D := D)
  have hU : Ub ≤ a := by omega
  obtain ⟨k, p, hk1, hkK, hp, hi⟩ := lev_decomp hD K ((a - Ub) / 72) (by omega)
    (by unfold lvB at h2; omega)
  refine ⟨k, p, (a - Ub) % 72, hk1, hkK, hp, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [lvB_sub, ← hi]; omega

theorem lv_range (k p : ℕ) (hp : p < D * 2 ^ k) (o : ℕ) (ho : o < 72) :
    lvB D k ≤ lvB D k + 72 * p + o ∧ lvB D k + 72 * p + o < lvB D (k + 1) := by
  rw [lvB_succ]; omega

theorem lvB_lt_iff {k k' : ℕ} : lvB D k < lvB D k' → k < k' := by
  intro h; by_contra hc; have := lvB_mono (D := D) (show k' ≤ k by omega); omega

theorem dp_dec (hD : 1 ≤ D) (a : ℕ) (h1 : dpB D K 1 ≤ a) (h2 : a < dpB D K (K + 1)) :
    ∃ k c, 1 ≤ k ∧ k ≤ K ∧ c < D * 2 ^ k ∧ a = dpB D K k + c := by
  have e1 : dpB D K 1 = DPb D K := by unfold dpB; simp
  have hK2 : 2 ≤ 2 ^ (K + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : D * (2 ^ (K + 1) - 1) = D * (2 ^ (K + 1) - 2) + D := by
    rw [show 2 ^ (K + 1) - 1 = (2 ^ (K + 1) - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
  obtain ⟨k, c, hk1, hkK, hc, hi⟩ := lev_decomp hD K (a - DPb D K + D) (by omega)
    (by unfold dpB at h2; omega)
  refine ⟨k, c, hk1, hkK, hc, ?_⟩
  have hk2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  have e3 : D * (2 ^ k - 1) = D * (2 ^ k - 2) + D := by
    rw [show 2 ^ k - 1 = (2 ^ k - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
  unfold dpB; omega

theorem dp_range (hD : 1 ≤ D) (k c : ℕ) (hk : 1 ≤ k) (hc : c < D * 2 ^ k) :
    dpB D K k ≤ dpB D K k + c ∧ dpB D K k + c < dpB D K (k + 1) := by
  rw [dpB_succ k hk]; omega

theorem dpB_lt_iff (hD : 1 ≤ D) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') : dpB D K k < dpB D K k' → k < k' := by
  intro h; by_contra hc
  have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : D * (2 ^ k' - 2) ≤ D * (2 ^ k - 2) := Nat.mul_le_mul_left _ (by omega)
  unfold dpB at h; omega

theorem dpW_next (A : AH s σ q) (init : Bool) (π : Equiv.Perm (Fin (LL s).nL))
    (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (k c : ℕ) (hjk : jS s < k) (hkK : k ≤ K) :
    dpW (stepR s q R1) (newσ s σ q init π) k c = dpW s σ k c := by
  have hids : (stepR s q R1).ids k = s.ids k := by
    show idsN s q.addr k = _
    unfold idsN; rw [if_neg (by omega), if_neg (by omega)]
  unfold dpW; rw [hids, newσ_ne init π k (by omega)]

/-- DP table of the rebuilt level. -/
theorem dp_j (A : AH s σ q) (init : Bool) (π : Equiv.Perm (Fin (LL s).nL))
    (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (c : ℕ) (hc : c < (LL s).nL) :
    outF (LL s) (mAA s σ q init) π (dpB D K (jS s) + c) =
      encM (stepR s q R1) true (newσ s σ q init π) (dpB D K (jS s) + c) := by
  have H := A.H
  have hjK := jS_le H.hs
  have hj1 := jS_pos (by have := A.hK; omega) s
  have e := outF_dpj (LL s) A.ok A.hA (mAA s σ q init) π ⟨c, hc⟩
  simp only at e
  rw [show (LL s).DPj = dpB D K (jS s) from rfl] at e
  rw [e, encM_dp _ true _ H.hD _ c hj1 hjK hc, if_pos ((full_next H.hs A.hK R1 _).mpr (Or.inl rfl))]
  unfold dpW
  rw [show (stepR s q R1).ids (jS s) = idsN s q.addr (jS s) from rfl, ← A.MM_eq init]
  have hM := A.MM_le init
  by_cases h : c < (LL s).nL - MM s σ q init
  · rw [dif_pos h, if_pos (by have : (LL s).nL = D * 2 ^ jS s := rfl; omega)]
    congr 1
    have hlt : MM s σ q init + c < (LL s).nL := by omega
    rw [newσ_j init π hjK _ hlt]
    unfold eP
    simp only [Equiv.symm_trans_apply]
    congr 2
    rw [eq_comm, Equiv.symm_apply_eq]
    apply Fin.ext
    rw [A.gE_val init]
    unfold gN; rw [if_pos (by simpa using h)]
  · rw [dif_neg h, if_neg (by have : (LL s).nL = D * 2 ^ jS s := rfl; omega)]

theorem dpB_mono' {k k' : ℕ} (h : k ≤ k') : dpB D K k ≤ dpB D K k' := by
  unfold dpB
  have : 2 ^ k ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) h
  have : D * (2 ^ k - 2) ≤ D * (2 ^ k' - 2) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **U3e.** The memory after the rebuild encodes the next state under the new hidden permutations. -/
theorem outF_eq (A : AH s σ q) (init : Bool) (hinit : init = false → s = s0 w N D K)
    (π : Equiv.Perm (Fin (LL s).nL)) (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (hR1 : IsR1 s σ q R1) :
    outF (LL s) (mAA s σ q init) π = encM (stepR s q R1) true (newσ s σ q init π) := by
  have H := A.H
  have hD := H.hD
  have hjK := jS_le H.hs
  have hj1 := jS_pos (by have := A.hK; omega) s
  set j := jS s with hj
  funext a
  have hok := A.ok; have hA := A.hA
  have hLb : (LL s).Lb = lvB D j := RLj_Lb D K j
  have hRt : (LL s).Rt = 1 := rfl
  have hUb : (LL s).Ub = 145 := rfl
  have hnL : (LL s).nL = D * 2 ^ j := rfl
  have hWb : (LL s).Wb = lvB D (K + 1) + 72 := rfl
  have hDPlo : (LL s).DPlo = dpB D K 1 := by show DPb D K = _; unfold dpB; simp
  have hDPhi : (LL s).DPhi = dpB D K j := rfl
  have hDPj : (LL s).DPj = dpB D K j := rfl
  have hl1 : lvB D 1 = 145 + 72 * D := lvB_one
  have hm1 := lvB_mono (D := D) (show 1 ≤ j from hj1)
  have hm2 := lvB_mono (D := D) (show j + 1 ≤ K + 1 by omega)
  have hls : lvB D (j + 1) = lvB D j + 72 * (D * 2 ^ j) := lvB_succ j
  have hWD : lvB D (K + 1) + 72 ≤ dpB D K 1 := by
    unfold dpB DPb W3b Wb; simp only [Nat.pow_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero]; omega
  have hd1 := dpB_mono' (D := D) (K := K) (show 1 ≤ j from hj1)
  have hd2 := dpB_mono' (D := D) (K := K) (show j + 1 ≤ K + 1 by omega)
  have hds : dpB D K (j + 1) = dpB D K j + D * 2 ^ j := dpB_succ j hj1
  have hQ : Qb D K = dpB D K (K + 1) := rfl
  have hRt1 : Rt = 1 := rfl
  have hUb1 : Ub = 145 := rfl
  have notIn : ∀ a, (a < 1 ∨ dpB D K (j + 1) ≤ a) → ¬ inReg (LL s) a := by
    intro a h ⟨h1, h2⟩; rw [hRt] at h1; rw [hDPj, hnL] at h2; omega
  have z' : ∀ a, (a < Rt ∨ (Rt + 72 ≤ a ∧ a < lvB D 1) ∨ (lvB D (K + 1) ≤ a ∧ a < dpB D K 1) ∨
      dpB D K (K + 1) ≤ a) → encM (stepR s q R1) true (newσ s σ q init π) a = z w :=
    fun a h => encM_zero_of (s := stepR s q R1) (σ := newσ s σ q init π) true a h
  have z0 : ∀ a, (a < Rt ∨ (Rt + 72 ≤ a ∧ a < lvB D 1) ∨ (lvB D (K + 1) ≤ a ∧ a < dpB D K 1) ∨
      dpB D K (K + 1) ≤ a) → encM s init σ a = z w :=
    fun a h => encM_zero_of (s := s) (σ := σ) init a h
  -- 1. cell 0
  by_cases c1 : a < 1
  · rw [outF_out _ hok hA _ _ a (notIn a (Or.inl c1)), show a = 0 by omega, z' 0 (Or.inl (by rw [hRt1]; omega))]
    exact mA_zero H init _ _
  -- 2. root
  by_cases c2 : a < 1 + 72
  · have := root_eq A init hinit π R1 (a - 1) (by omega)
    rw [hRt1, show 1 + (a - 1) = a by omega] at this
    exact this
  -- 3. gap
  by_cases c3 : a < 145
  · rw [outF_gap _ hok hA _ _ a (by rw [hRt]; show 1 + 72 ≤ a; omega) (by rw [hUb]; exact c3),
      z' a (Or.inr (Or.inl ⟨by omega, by omega⟩))]
    show mAt s σ q init D (D * nL s) a = _
    rw [mAt_low H init _ _ a (by omega) (by omega), z0 a (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  -- 4. unit buffer
  by_cases c4 : a < lvB D 1
  · rw [outF_low _ hok hA _ _ a (by rw [hUb]; omega) (by rw [hLb]; omega),
      z' a (Or.inr (Or.inl ⟨by omega, c4⟩))]
  -- 5. levels
  by_cases c5 : a < lvB D (K + 1)
  · obtain ⟨k, p, o, hk1, hkK, hp, ho, rfl⟩ := lv_dec hD a (by omega) c5
    have hr := lv_range (D := D) k p hp o ho
    rw [encM_lv _ true _ hD k p o hk1 hkK hp ho]
    rcases Nat.lt_trichotomy k j with hk | hk | hk
    · have hm := lvB_mono (D := D) (show k + 1 ≤ j by omega)
      rw [outF_low _ hok hA _ _ _ (by rw [hUb]; omega) (by rw [hLb]; omega), if_neg]
      rw [full_next H.hs A.hK R1 k]; omega
    · subst hk
      have e := outF_lev _ hok hA (mAA s σ q init) π (⟨p, hp⟩ : Fin (LL s).nL) (⟨o, ho⟩ : Fin sR)
      rw [show lvB D j + 72 * p + o = (LL s).Lb + sR * ((⟨p, hp⟩ : Fin (LL s).nL) : ℕ) +
        ((⟨o, ho⟩ : Fin sR) : ℕ) by rw [hLb]]
      rw [e, lev_j A init π R1 ⟨p, hp⟩, if_pos ((full_next H.hs A.hK R1 _).mpr (Or.inl rfl))]
    · have hm := lvB_mono (D := D) (show j + 1 ≤ k by omega)
      rw [outF_mid _ hok hA _ _ _ (by rw [hLb, hnL, show sR = 72 from rfl]; omega) (by rw [hWb]; omega)]
      have := slot_gt A init π R1 hR1 k p o hk hkK hp ho
      rw [encM_lv _ true _ hD k p o hk1 hkK hp ho] at this
      exact this
  -- 6. above the levels
  by_cases c6 : a < lvB D (K + 1) + 72
  · rw [outF_mid _ hok hA _ _ _ (by rw [hLb, hnL, show sR = 72 from rfl]; omega) (by rw [hWb]; exact c6),
      z' a (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
    show mAt s σ q init D (D * nL s) a = _
    rw [mA_out H init _ _ a (by omega), z0 a (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
  -- 7. work regions
  by_cases c7 : a < dpB D K 1
  · rw [outF_work _ hok hA _ _ a (by rw [hWb]; omega) (by rw [hDPlo]; exact c7),
      z' a (Or.inr (Or.inr (Or.inl ⟨by omega, c7⟩)))]
    split_ifs
    · rfl
    · show mAt s σ q init D (D * nL s) a = _
      rw [mA_out H init _ _ a (by omega), z0 a (Or.inr (Or.inr (Or.inl ⟨by omega, c7⟩)))]
  -- 8. DP tables
  by_cases c8 : a < dpB D K (K + 1)
  · obtain ⟨k, c, hk1, hkK, hc, rfl⟩ := dp_dec hD a (by omega) c8
    have hr := dp_range (K := K) hD k c hk1 hc
    rcases Nat.lt_trichotomy k j with hk | hk | hk
    · have hm := dpB_mono' (D := D) (K := K) (show k + 1 ≤ j by omega)
      rw [outF_dplow _ hok hA _ _ _ (by rw [hDPlo]; omega) (by rw [hDPhi]; omega),
        encM_dp _ true _ hD k c hk1 hkK hc, if_neg]
      rw [full_next H.hs A.hK R1 k]; omega
    · subst hk; exact dp_j A init π R1 c hc
    · have hm := dpB_mono' (D := D) (K := K) (show j + 1 ≤ k by omega)
      rw [outF_out _ hok hA _ _ _ (notIn _ (Or.inr (by omega))),
        encM_dp _ true _ hD k c hk1 hkK hc]
      show mAt s σ q init D (D * nL s) _ = _
      rw [mA_out H init _ _ _ (by omega), encM_dp _ init _ hD k c hk1 hkK hc,
        dpW_next A init π R1 k c hk hkK]
      have hfull : full (stepR s q R1) k ↔ full s k := by
        rw [full_next H.hs A.hK R1 k]
        constructor
        · rintro (h | ⟨-, h⟩)
          · omega
          · exact h
        · intro h; exact Or.inr ⟨hk, h⟩
      by_cases hf : full s k
      · rw [if_pos hf, if_pos (hfull.mpr hf)]
      · rw [if_neg hf, if_neg (fun h => hf (hfull.mp h))]
  -- 9. above everything
  rw [outF_out _ hok hA _ _ _ (notIn _ (Or.inr (by omega))), z' a (Or.inr (Or.inr (Or.inr (by omega))))]
  exact mA_high H init _ _ a (by rw [hQ]; omega)

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.SecA =====
section

set_option autoImplicit false

/-! # PerfORAM.SecA — U4 (part 1): the encoding of the next state ignores levels below `jS s`

`encM_nrm`: resetting the hidden permutations of levels `< jS s` does not change
`encM (stepR s q R1) true`. -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt

variable {w N D K : ℕ} {s : St w N D K} {q : Req w N}

section
variable (hs : Inv s) (hK : 2 ≤ K) (R1 : Finset (Fin (K + 1) × ℕ × ℕ)) (τ : Hid (nn D K))
include hs hK

theorem slotOf_nrm (k e : ℕ) (hk : jS s ≤ k) :
    slotOf (Glue.nrm (nn D K) (jF s (jS_le hs)) τ) k e = slotOf τ k e := by
  unfold slotOf Glue.nrm
  split_ifs with h1 h2
  · exfalso; simp only [jF, Fin.lt_def] at h2; omega
  · rfl
  · rfl

theorem elemOf_nrm (k p : ℕ) (hk : jS s ≤ k) :
    elemOf (Glue.nrm (nn D K) (jF s (jS_le hs)) τ) k p = elemOf τ k p := by
  unfold elemOf Glue.nrm
  split_ifs with h1 h2
  · exfalso; simp only [jF, Fin.lt_def] at h2; omega
  · rfl
  · rfl

theorem ptrOf_nrm (c : ℕ) :
    ptrOf (stepR s q R1) (Glue.nrm (nn D K) (jF s (jS_le hs)) τ) c = ptrOf (stepR s q R1) τ c := by
  unfold ptrOf
  show (if locN s q.addr c = 0 then (0, 0) else (locN s q.addr c,
    slotOf _ (locN s q.addr c) ((idsN s q.addr (locN s q.addr c)).idxOf c))) =
    (if locN s q.addr c = 0 then (0, 0) else (locN s q.addr c,
    slotOf τ (locN s q.addr c) ((idsN s q.addr (locN s q.addr c)).idxOf c)))
  split_ifs with h0
  · rfl
  · rw [slotOf_nrm hs hK τ]
    by_cases hj : locN s q.addr c = jS s
    · omega
    · obtain ⟨h1, h2⟩ := locN_cases (q := q) hs c hj
      omega

theorem liveRec_nrm (b p : ℕ) :
    liveRec (stepR s q R1) (Glue.nrm (nn D K) (jF s (jS_le hs)) τ) b p = liveRec (stepR s q R1) τ b p := by
  funext o; unfold liveRec; rw [ptrOf_nrm hs hK, ptrOf_nrm hs hK]

theorem rootRec_nrm :
    rootRec (stepR s q R1) (Glue.nrm (nn D K) (jF s (jS_le hs)) τ) = rootRec (stepR s q R1) τ := by
  funext o; unfold rootRec; rw [ptrOf_nrm hs hK, ptrOf_nrm hs hK]

theorem full_ge (k : ℕ) (hf : full (stepR s q R1) k) : jS s ≤ k := by
  rcases (full_next hs hK R1 k).mp hf with h | ⟨h, -⟩ <;> omega

theorem encM_nrm :
    encM (stepR s q R1) true (Glue.nrm (nn D K) (jF s (jS_le hs)) τ) = encM (stepR s q R1) true τ := by
  funext a
  unfold encM
  simp only
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [rootRec_nrm hs hK]
  · have hk := full_ge hs hK R1 _ h3
    unfold slotRec
    rw [elemOf_nrm hs hK τ _ _ hk, liveRec_nrm hs hK]
  · rfl
  · have hk := full_ge hs hK R1 _ h5
    unfold dpW
    rw [slotOf_nrm hs hK τ _ _ hk]
  · rfl
  · rfl
end

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.SecB =====
section

set_option autoImplicit false

/-! # PerfORAM.SecB — U4 (part 2): the lookup trace determines the reveal vector -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt

variable {w N D K : ℕ}

theorem flatMap_eq_of_len {α β : Type*} (L : List α) (f g : α → List β)
    (hl : ∀ a ∈ L, (f a).length = (g a).length) (h : L.flatMap f = L.flatMap g) :
    ∀ a ∈ L, f a = g a := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (hl x (by simp))
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) h2 a ha

theorem pT_len (s : St w N D K) (n x : ℕ) : (pT s n x).length = 145 := by
  unfold pT; simp

theorem pT_inj (s : St w N D K) (n x y : ℕ) (h : pT s n x = pT s n y) : x = y := by
  have := congrArg (fun l => l[1]?) h
  simp [pT] at this
  omega

theorem trL_inj (s : St w N D K) (v v' : ℕ → ℕ) (h : trL s v = trL s v') :
    ∀ n, n < D * nL s → v n = v' n := by
  unfold trL at h
  have h1 := List.append_cancel_left h
  have hlen : ∀ (u : ℕ → ℕ) jd, ((List.range' (jd * nL s) (nL s)).flatMap (fun n => pT s n (u n)) ++ uT D jd).length
      = nL s * 145 + 72 := by
    intro u jd
    simp only [List.length_append, List.length_flatMap, pT_len, uT, List.length_map, List.length_range,
      List.map_const', List.sum_replicate, List.length_range', smul_eq_mul]
  have h2 := flatMap_eq_of_len _ _ _ (fun jd _ => by rw [hlen v jd, hlen v' jd]) h1
  intro n hn
  have hnL : 0 < nL s := by
    rcases Nat.eq_zero_or_pos (nL s) with h0 | h0
    · rw [h0] at hn; simp at hn
    · exact h0
  set jd := n / nL s with hjd
  have hjdD : jd < D := by rw [hjd]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hn)
  have h3 := h2 jd (by simp; omega)
  have h4 := List.append_cancel_right h3
  have h5 := flatMap_eq_of_len _ _ _ (fun n _ => by rw [pT_len, pT_len]) h4
  have hmem : n ∈ List.range' (jd * nL s) (nL s) := by
    rw [List.mem_range'_1]
    have e1 := Nat.div_mul_le_self n (nL s)
    have e2 := Nat.lt_div_mul_add (a := n) hnL
    rw [← hjd] at e1 e2
    constructor <;> omega
  exact pT_inj s n _ _ (h5 n hmem)

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.SecC =====
section

set_option autoImplicit false

/-! # PerfORAM.SecC — U4 (part 3): the frame data

Frame state `FS` (abstract state, init flag, last answer), public part `pubF` (counter, top flag,
revealed (level, slot) pairs), trace set `Vp`, trace decoding `dec`, steps `stepF`/`pstepF`. -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt Finset EmbedR

variable {w N D K : ℕ}

theorem unif_image {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (hf : Set.InjOn f S)
    (h : S.Nonempty) :
    PMF.uniformOfFinset (S.image f) (h.image f) = (PMF.uniformOfFinset S h).map f := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFinset_apply]
  by_cases hb : b ∈ S.image f
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [if_pos hb, tsum_eq_single a]
    · rw [if_pos rfl, PMF.uniformOfFinset_apply_of_mem (ha := ha), Finset.card_image_of_injOn hf]
    · intro a' ha'
      split_ifs with h1
      · by_cases ha'S : a' ∈ S
        · exact absurd (hf ha'S ha h1.symm) ha'
        · simp [PMF.uniformOfFinset_apply_of_notMem (ha := ha'S)]
      · rfl
  · rw [if_neg hb]; symm
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    split_ifs with h1
    · have : a ∉ S := fun haS => hb (h1 ▸ Finset.mem_image_of_mem f haS)
      simp [PMF.uniformOfFinset_apply_of_notMem (ha := this)]
    · rfl

structure FS (w N D K : ℕ) where
  s : St w N D K
  init : Bool
  ans : Word w

abbrev PubT (K : ℕ) := ℕ × Bool × Finset (Fin (K + 1) × ℕ)

def sP (p : PubT K) : St w N D K := { s0 w N D K with t := p.1, top := p.2.1 }

def pubF (x : FS w N D K) : PubT K := (x.s.t, x.s.top, x.s.R.image fun y => (y.1, y.2.2))

def extV (s : St w N D K) (v : Fin (Abs.r s) → ℕ) : ℕ → ℕ := fun n => if h : n < Abs.r s then v ⟨n, h⟩ else 0

variable (w N D K) in
noncomputable def VpubP (p : PubT K) : Finset (Fin (Abs.r (sP (w := w) (N := N) (D := D) p)) → ℕ) := by
  classical exact (Fintype.piFinset fun i => Finset.range (nn D K (kk (sP p) i))).filter fun v =>
    (∀ i, ∀ y ∈ p.2.2, y.1 = kk (sP p) i → y.2 ≠ v i) ∧ ∀ i j, kk (sP p) i = kk (sP p) j → v i = v j → i = j

section
variable (hC : CompactStmt)

noncomputable def Tp (p : PubT K) (v : Fin (Abs.r (sP (w := w) (N := N) (D := D) p)) → ℕ) : Trace :=
  trL (sP (w := w) (N := N) (D := D) p) (extV _ v) ++ circTrace (rbc (w := w) hC D K (jOf K p.1))

variable (w N D K) in
noncomputable def Vp (p : PubT K) : Finset Trace := by
  classical exact (VpubP w N D K p).image (Tp hC p)

open Classical in
variable (w N D K) in
noncomputable def dec (p : PubT K) (tr : Trace) : Fin (Abs.r (sP (w := w) (N := N) (D := D) p)) → ℕ :=
  if h : ∃ v, Tp (w := w) (N := N) (D := D) hC p v = tr then Classical.choose h else fun _ => 0

variable (w N D K) in
noncomputable def pstepF (p : PubT K) (tr : Trace) : PubT K := by
  classical exact (tNext K p.1, topNext K p.1 p.2.1,
    (p.2.2 ∪ univ.image fun i => (kk (sP (w := w) (N := N) (D := D) p) i, dec w N D K hC p tr i)).filter
      fun y => jOf K p.1 < y.1.val)

noncomputable def stepF (x : FS w N D K) (q : Req w N) (tr : Trace) : FS w N D K :=
  ⟨stepR x.s q (newR (kk x.s) (ee x.s q.addr) x.s.R (dec w N D K hC (pubF x) tr)), true, x.s.dat q.addr⟩
end

theorem trL_congr (s : St w N D K) (v v' : ℕ → ℕ) (h : ∀ n, n < D * nL s → v n = v' n) :
    trL s v = trL s v' := by
  unfold trL
  congr 1
  apply List.flatMap_congr
  intro jd hjd
  rw [List.mem_range'_1] at hjd
  congr 1
  apply List.flatMap_congr
  intro n hn
  rw [List.mem_range'_1] at hn
  have : jd * nL s + nL s ≤ D * nL s := by
    have := Nat.mul_le_mul_right (nL s) (show jd + 1 ≤ D by omega); rw [Nat.add_mul, one_mul] at this; exact this
  rw [h n (by omega)]

theorem Tp_inj (hC : CompactStmt) (p : PubT K) (v v' : Fin (Abs.r (sP (w := w) (N := N) (D := D) p)) → ℕ)
    (h : Tp hC p v = Tp hC p v') : v = v' := by
  unfold Tp at h
  have h1 := List.append_cancel_right h
  funext i
  have := trL_inj _ _ _ h1 i i.2
  simpa [extV, i.2] using this

theorem dec_Tp (hC : CompactStmt) (p : PubT K) (v : Fin (Abs.r (sP (w := w) (N := N) (D := D) p)) → ℕ) :
    dec w N D K hC p (Tp hC p v) = v := by
  have h : ∃ v', Tp (w := w) (N := N) (D := D) hC p v' = Tp hC p v := ⟨v, rfl⟩
  unfold dec; rw [dif_pos h]
  exact Tp_inj hC p _ _ (Classical.choose_spec h)

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.SecD =====
section

set_option autoImplicit false

/-! # PerfORAM.SecD — U4 (part 4): one access, in the frame's form -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt Finset EmbedR

variable {w N D K : ℕ}

/-- Parameter conditions of the large-`N` construction. -/
structure PH (hC : CompactStmt) (w N D K fuel : ℕ) : Prop where
  hD : 1 ≤ D
  hK : 2 ≤ K
  hcap : 2 ^ (D + 1) ≤ D * 2 ^ (K - 1)
  hBw : D * 2 ^ K + 4 * 2 ^ (D + 1) + 8 < 2 ^ w
  hN : N ≤ 64 * 2 ^ D
  hNw : N < 2 ^ w
  hKw : K < 2 ^ w
  hw11 : 11 ≤ w
  htw : 2 ^ (K - 1) ≤ 2 ^ w
  hRb : ∀ j, 1 ≤ j → j ≤ K → RbCond (w := w) D K j
  hplen : ∀ t top, (prog (w := w) D K t top).length < 2 ^ w
  hclen : ∀ j, (rbc (w := w) hC D K j).length < 2 ^ w * 2 ^ w
  hfuel : ∀ t top, (prog (w := w) D K t top).length + 1 +
    (2 * OblivCircuit.Circuit.cost (rbc (w := w) hC D K (jOf K t)) + 2 * (rbc (w := w) hC D K (jOf K t)).length) + 2
      ≤ fuel

/-- Frame invariant. -/
abbrev InvF (x : FS w N D K) : Prop :=
  Inv x.s ∧ Unrev x.s ∧ DatI x.s ∧ (x.init = false → x.s = s0 w N D K)

noncomputable def encF (x : FS w N D K) (σ : Hid (nn D K)) : Regs w 1021 × Mem w :=
  (encR x.s.t x.s.top x.init x.ans, encM x.s x.init σ)

noncomputable def consF (x : FS w N D K) : Finset (Hid (nn D K)) := consS (nn D K) x.s.R

theorem PH.lh {hC : CompactStmt} {fuel : ℕ} (P : PH hC w N D K fuel) {x : FS w N D K} (hx : InvF x)
    {σ : Hid (nn D K)} (hσ : σ ∈ consR (nn D K) x.s.R) (q : Req w N) : LH x.s σ q where
  hD := P.hD
  hK := by have := P.hK; omega
  hs := hx.1
  hu := hx.2.1
  hdI := hx.2.2.1
  hσ := hσ
  ha := by have := q.addr.2; have := P.hN; omega
  hNw := P.hNw
  hKw := P.hKw
  hnw := by have := P.hBw; omega
  hw := by have := P.hBw; have := Nat.one_le_two_pow (n := D + 1); omega

theorem PH.ah {hC : CompactStmt} {fuel : ℕ} (P : PH hC w N D K fuel) {x : FS w N D K} (hx : InvF x)
    {σ : Hid (nn D K)} (hσ : σ ∈ consR (nn D K) x.s.R) (q : Req w N) : AH x.s σ q :=
  ⟨P.lh hx hσ q, P.hK, P.hcap, P.hBw⟩

theorem isR1_rev {s : St w N D K} {σ : Hid (nn D K)} {q : Req w N} (H : LH s σ q) :
    IsR1 s σ q (newR (kk s) (ee s q.addr) s.R (rev (kk s) (ee s q.addr) (fun i => ee_lt s H.hs q.addr i) σ)) := by
  intro x
  rw [mem_newR]
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, by rw [rev_eq H]⟩
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, by rw [rev_eq H]⟩

section
variable (hC : CompactStmt)

/-- The frame output of one access for reveal vector `v` and hidden permutations `τ`. -/
noncomputable def outA (x : FS w N D K) (q : Req w N) (v : Fin (Abs.r x.s) → ℕ) (τ : Hid (nn D K)) :
    Option (Regs w 1021 × Mem w × Trace) :=
  some (encR (tNext K x.s.t) (topNext K x.s.t x.s.top) true (x.s.dat q.addr),
    encM (stepR x.s q (newR (kk x.s) (ee x.s q.addr) x.s.R v)) true τ, Tp hC (pubF x) v)

noncomputable def EF (x : FS w N D K) (q : Req w N) (hj : jS x.s ≤ K) :
    Hid (nn D K) → Equiv.Perm (Fin (nn D K (jF x.s hj))) → Equiv.Perm (Fin (nn D K (jF x.s hj))) :=
  fun σ π => eP x.s σ q x.init π

theorem EF_bij (x : FS w N D K) (q : Req w N) (hj : jS x.s ≤ K) (σ : Hid (nn D K)) :
    Function.Bijective (EF x q hj σ) := by
  rw [← Finite.injective_iff_bijective]
  intro π π' h
  unfold EF eP at h
  have h2 := congrArg Equiv.symm h
  simp only [Equiv.symm_symm] at h2
  exact Equiv.ext fun i => (gE x.s σ q x.init).injective (congrArg (fun f => f i) h2)

theorem Φ_eq (x : FS w N D K) (q : Req w N) (hj : jS x.s ≤ K) (σ : Hid (nn D K))
    (π : Equiv.Perm (Fin (nn D K (jF x.s hj)))) :
    Glue.Φ (nn D K) (jF x.s hj) (EF x q hj) σ π = newσ x.s σ q x.init π := by
  funext k
  unfold Glue.Φ newσ
  by_cases hk : k = jF x.s hj
  · subst hk
    rw [Function.update_self]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · rw [Function.update_of_ne hk, dif_neg]
    intro h; apply hk; exact Fin.ext h

theorem run_eq {fuel : ℕ} (P : PH hC w N D K fuel) (O : Oracle w) {x : FS w N D K} (hx : InvF x)
    (q : Req w N) {σ : Hid (nn D K)} (hσ : σ ∈ consR (nn D K) x.s.R) :
    (M hC D K).run O fuel (setIn (encF x σ).1 q.encode) (encF x σ).2 =
      (PMF.uniformOfFintype (Equiv.Perm (Fin (nn D K (jF x.s (jS_le hx.1)))))).map fun π =>
        outA hC x q (rev (kk x.s) (ee x.s q.addr) (fun i => ee_lt x.s hx.1 q.addr i) σ)
          (Glue.Φ (nn D K) (jF x.s (jS_le hx.1)) (EF x q (jS_le hx.1)) σ π) := by
  have A := P.ah hx hσ q
  have H := A.H
  have hjK := jS_le hx.1
  have hj1 := jS_pos (by have := P.hK; omega) x.s
  have hRb := P.hRb (jS x.s) hj1 hjK
  have hrun := Run.run_access hC H x.init hx.2.2.2 x.ans O fuel P.hw11
    (by have := hx.1.ht; have := P.htw; omega) hRb (A.rbIn x.init) (mA_zero H x.init _ _)
    (fun a ha _ => mA_high H x.init _ _ a ha) (P.hplen _ _) (P.hclen _) (P.hfuel _ _)
  unfold encF
  rw [hrun]
  congr 1
  funext π
  unfold outA
  rw [Φ_eq x q (jS_le hx.1) σ π, ← outF_eq A x.init hx.2.2.2 π _ (isR1_rev H)]
  congr 3
  unfold Tp
  congr 1
  show trL x.s (revS x.s σ q) = trL x.s _
  apply trL_congr
  intro n hn
  unfold extV
  split_ifs with h
  · exact (rev_eq H ⟨n, h⟩).symm
  · exact absurd hn h
end

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.SecE =====
section

set_option autoImplicit false

/-! # PerfORAM.SecE — U4 (part 5): the frame step equation -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt Finset EmbedR

variable {w N D K : ℕ}

section
variable (hC : CompactStmt)

open Classical in
variable (w N D K) in
/-- The frame's trace sets (made nonempty). -/
noncomputable def VF (p : PubT K) : Finset Trace :=
  if (Vp w N D K hC p).Nonempty then Vp w N D K hC p else {[]}

theorem VF_ne (p : PubT K) : (VF w N D K hC p).Nonempty := by
  classical
  unfold VF; split_ifs with h
  · exact h
  · exact Finset.singleton_nonempty _

/-- The trace of one access, typed by the state. -/
noncomputable def TpS (x : FS w N D K) (v : Fin (Abs.r x.s) → ℕ) : Trace :=
  trL x.s (extV x.s v) ++ circTrace (rbc (w := w) hC D K (jOf K x.s.t))

theorem TpS_eq (x : FS w N D K) (v : Fin (Abs.r x.s) → ℕ) : TpS hC x v = Tp hC (pubF x) v := rfl

theorem TpS_inj (x : FS w N D K) : Function.Injective (TpS hC x) := by
  intro v v' h
  exact Tp_inj hC (pubF x) v v' h

theorem stepF_TpS (x : FS w N D K) (q : Req w N) (v : Fin (Abs.r x.s) → ℕ) :
    stepF hC x q (TpS hC x v) =
      ⟨stepR x.s q (newR (kk x.s) (ee x.s q.addr) x.s.R v), true, x.s.dat q.addr⟩ := by
  have h : dec w N D K hC (pubF x) (TpS hC x v) = v := dec_Tp hC (pubF x) v
  unfold stepF; rw [h]

theorem Vp_eq (x : FS w N D K) :
    Vp w N D K hC (pubF x) = (Vpub (kk x.s) (nn D K) x.s.R).image (TpS hC x) := by
  classical
  ext tr
  unfold Vp
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, ?_, rfl⟩
    unfold VpubP at hv
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hv
    unfold Vpub
    refine Finset.mem_filter.mpr ⟨h1, fun i y hy hyk => h2 i (y.1, y.2.2) ?_ hyk, h3⟩
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, ?_, rfl⟩
    unfold Vpub at hv
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hv
    unfold VpubP
    refine Finset.mem_filter.mpr ⟨h1, ?_, h3⟩
    intro i y hy hyk
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact h2 i z hz hyk

theorem unif_congr {α : Type*} {S S' : Finset α} (h : S = S') (hS : S.Nonempty) (hS' : S'.Nonempty) :
    PMF.uniformOfFinset S hS = PMF.uniformOfFinset S' hS' := by subst h; rfl

theorem filter_j (x : FS w N D K) (hj : jS x.s ≤ K) (R : Finset (Fin (K + 1) × ℕ × ℕ)) :
    R.filter (fun y => jF x.s hj < y.1) = R.filter (fun y => jS x.s < y.1.val) := by
  apply Finset.filter_congr
  intro y _
  simp [jF, Fin.lt_def]

set_option maxHeartbeats 1000000 in
theorem hstep_F {fuel : ℕ} (P : PH hC w N D K fuel) (O : Oracle w) (x : FS w N D K) (hx : InvF x)
    (q : Req w N) :
    (PMF.uniformOfFinset (consF x) (consS_nonempty _ _)).bind
        (fun ρ => (M hC D K).run O fuel (setIn (encF x ρ).1 q.encode) (encF x ρ).2) =
      (PMF.uniformOfFinset (VF w N D K hC (pubF x)) (VF_ne hC _)).bind fun tr =>
        (PMF.uniformOfFinset (consF (stepF hC x q tr)) (consS_nonempty _ _)).map fun ρ' =>
          some ((encF (stepF hC x q tr) ρ').1, (encF (stepF hC x q tr) ρ').2, tr) := by
  classical
  have hs := hx.1
  have hjK := jS_le hs
  have ha : (q.addr : ℕ) / 64 < 2 ^ D := by have := q.addr.2; have := P.hN; omega
  have hR := hs.hR
  obtain ⟨σ0, hσ0⟩ := consR_nonempty hR
  have hV : (Vpub (kk x.s) (nn D K) x.s.R).Nonempty :=
    ⟨_, rev_mem_Vpub (ee_lt x.s hs q.addr) (hfresh x.s hs q.addr) (hdist x.s hs q.addr ha) hσ0⟩
  have hglue := Glue.access_glue (n := nn D K) (kk x.s) (ee x.s q.addr) (ee_lt x.s hs q.addr)
    (jF x.s hjK) (EF x q hjK) (EF_bij x q hjK) hR (hfresh x.s hs q.addr) (hdist x.s hs q.addr ha) hV
    (outA hC x q) (fun v τ => by unfold outA; rw [encM_nrm hs P.hK])
    (fun σ => (M hC D K).run O fuel (setIn (encF x σ).1 q.encode) (encF x σ).2)
    (fun σ hσ => run_eq hC P O hx q hσ)
  unfold consF
  rw [hglue]
  -- the right-hand side
  have hVF : VF w N D K hC (pubF x) = (Vpub (kk x.s) (nn D K) x.s.R).image (TpS hC x) := by
    have hne : (Vp w N D K hC (pubF x)).Nonempty := by
      rw [Vp_eq]; exact hV.image _
    unfold VF; rw [if_pos hne, Vp_eq]
  have e1 : PMF.uniformOfFinset (VF w N D K hC (pubF x)) (VF_ne hC _) =
      (PMF.uniformOfFinset (Vpub (kk x.s) (nn D K) x.s.R) hV).map (TpS hC x) := by
    rw [← unif_image _ _ (fun v _ v' _ h => TpS_inj hC x h) hV]
    exact unif_congr hVF _ _
  rw [e1, PMF.bind_map]
  congr 1
  funext v
  simp only [Function.comp_apply]
  rw [stepF_TpS]
  congr 1
end

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.SecF =====
section

set_option autoImplicit false

/-! # PerfORAM.SecF — U4 (part 6): perfect security of the large-`N` machine -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt Finset EmbedR

variable {w N D K : ℕ}

def FS0 (w N D K : ℕ) : FS w N D K := ⟨s0 w N D K, false, Word.zero w⟩

theorem full_s0 (k : ℕ) : ¬ full (s0 w N D K) k := by
  simp [full, fullB, s0]

theorem encM_s0 (σ : Hid (nn D K)) : encM (s0 w N D K) false σ = fun _ => Word.zero w := by
  funext a
  unfold encM
  simp only [full_s0, if_false]
  split_ifs <;> first | rfl | simp_all

theorem encR_zero : encR (w := w) 0 false false (Word.zero w) = fun _ => Word.zero w := by
  funext i
  unfold encR
  split_ifs <;> simp_all [wN_zero, z] <;> rfl

section
variable (hC : CompactStmt)

theorem pub_step (x : FS w N D K) (q : Req w N) (tr : Trace) :
    pubF (stepF hC x q tr) = pstepF w N D K hC (pubF x) tr := by
  classical
  unfold pubF pstepF stepF
  simp only
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only
  ext y
  simp only [stepR, Finset.mem_image, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z, ⟨hz, hzj⟩, rfl⟩
    refine ⟨?_, hzj⟩
    rcases (mem_newR).mp hz with h | ⟨i, rfl⟩
    · exact Or.inl ⟨z, h, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro ⟨h | ⟨i, rfl⟩, hj⟩
    · obtain ⟨z, hz, rfl⟩ := h
      exact ⟨z, ⟨(mem_newR).mpr (Or.inl hz), hj⟩, rfl⟩
    · exact ⟨_, ⟨(mem_newR).mpr (Or.inr ⟨i, rfl⟩), hj⟩, rfl⟩

theorem inv_stepF {fuel : ℕ} (P : PH hC w N D K fuel) (x : FS w N D K) (q : Req w N) (tr : Trace)
    (hx : InvF x) (htr : tr ∈ VF w N D K hC (pubF x)) : InvF (stepF hC x q tr) := by
  classical
  have hs := hx.1
  have ha : (q.addr : ℕ) / 64 < 2 ^ D := by have := q.addr.2; have := P.hN; omega
  obtain ⟨σ0, hσ0⟩ := consR_nonempty hs.hR
  have hV : (Vpub (kk x.s) (nn D K) x.s.R).Nonempty :=
    ⟨_, rev_mem_Vpub (ee_lt x.s hs q.addr) (hfresh x.s hs q.addr) (hdist x.s hs q.addr ha) hσ0⟩
  have hne : (Vp w N D K hC (pubF x)).Nonempty := by rw [Vp_eq]; exact hV.image _
  unfold VF at htr; rw [if_pos hne, Vp_eq, Finset.mem_image] at htr
  obtain ⟨v, hv, rfl⟩ := htr
  rw [stepF_TpS]
  refine ⟨inv_step P.hD P.hK P.hcap _ hs q ha v hv, unrev_step P.hD P.hK _ hs hx.2.1 q ha v,
    datI_step P.hD (by have := P.hK; omega) _ hx.2.2.1 q _, fun h => absurd h (by simp)⟩

/-- **U4.** The large-`N` machine is perfectly secure. -/
theorem secure {fuel : ℕ} (P : PH hC w N D K fuel) : StatSecure N (M (w := w) hC D K) fuel (fun _ => 0) := by
  classical
  refine statSecure_of_sim (M hC D K) fuel encF consF (fun x => consS_nonempty _ _) InvF
    (fun x => x.s.dat) pubF (VF w N D K hC) (VF_ne hC) (stepF hC) (pstepF w N D K hC) (FS0 w N D K)
    ⟨inv_s0, unrev_s0, datI_s0, fun _ => rfl⟩ ?_ rfl (pub_step hC) (fun x q tr hx htr => inv_stepF hC P x q tr hx htr)
    (fun x q tr _ _ => rfl) ?_ (fun O x q hx => hstep_F hC P O x hx q)
  · intro ρ _
    show (encR 0 false false (Word.zero w), encM (s0 w N D K) false ρ) = _
    rw [encR_zero, encM_s0]
  · intro x q tr ρ' _ _ _
    unfold encF stepF encR
    simp
end

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.Frame2 =====
section

/-! # PerfORAM.Frame2 — the real run as a map of the simulator (exported from `statSecure_of_sim`) -/

namespace PerfORAM

open OblivRAM

variable {w K N : ℕ}

theorem realRun_sim (M : Machine w K) (fuel : ℕ)
    {St Hid P : Type} (enc : St → Hid → Regs w K × Mem w)
    (cons : St → Finset Hid) (hcons : ∀ s, (cons s).Nonempty)
    (Inv : St → Prop) (dat : St → Fin N → Word w)
    (pub : St → P) (V : P → Finset Trace) (hV : ∀ p, (V p).Nonempty)
    (step : St → Req w N → Trace → St) (pstep : P → Trace → P)
    (s0 : St) (hs0 : Inv s0)
    (henc0 : ∀ ρ ∈ cons s0, enc s0 ρ = ((fun _ => Word.zero w), (fun _ => Word.zero w)))
    (hdat0 : dat s0 = fun _ => Word.zero w)
    (hpub : ∀ s q tr, pub (step s q tr) = pstep (pub s) tr)
    (hInv : ∀ s q tr, Inv s → tr ∈ V (pub s) → Inv (step s q tr))
    (hdat : ∀ s q tr, Inv s → tr ∈ V (pub s) →
      dat (step s q tr) = if q.isWrite then Function.update (dat s) q.addr q.data else dat s)
    (hans : ∀ s q tr ρ', Inv s → tr ∈ V (pub s) → ρ' ∈ cons (step s q tr) →
      (enc (step s q tr) ρ').1 0 = dat s q.addr)
    (hstep : ∀ (O : Oracle w) s (q : Req w N), Inv s →
      (PMF.uniformOfFinset (cons s) (hcons s)).bind
          (fun ρ => M.run O fuel (setIn (enc s ρ).1 q.encode) (enc s ρ).2) =
        (PMF.uniformOfFinset (V (pub s)) (hV _)).bind fun tr =>
          (PMF.uniformOfFinset (cons (step s q tr)) (hcons _)).map fun ρ' =>
            some ((enc (step s q tr) ρ').1, (enc (step s q tr) ρ').2, tr)) :
    ∀ (O : Oracle w) (A : Adversary w N) (T : ℕ),
      realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] =
        (simL V hV pstep T (pub s0)).map fun S => some (idealL A T S (dat s0) []) := by
  classical
  -- main induction
  have key : ∀ (O : Oracle w) (A : Adversary w N) (T : ℕ) (s : St) (h : Hist w), Inv s →
      (PMF.uniformOfFinset (cons s) (hcons s)).bind
          (fun ρ => realRun M fuel O A T (enc s ρ).1 (enc s ρ).2 h) =
        (simL V hV pstep T (pub s)).map fun S => some (idealL A T S (dat s) h) := by
    intro O A T
    induction T with
    | zero =>
      intro s h _
      simp only [realRun, simL, PMF.pure_map, idealL]
      exact PMF.bind_const _ _
    | succ T ih =>
      intro s h hs
      simp only [realRun]
      rw [← PMF.bind_bind, hstep O s (A h) hs, PMF.bind_bind]
      simp only [simL, PMF.map_bind, PMF.map_comp]
      apply bind_congr_supp
      intro tr htr
      have htrV : tr ∈ V (pub s) := by
        simpa [PMF.mem_support_uniformOfFinset_iff] using htr
      rw [PMF.bind_map]
      simp only [Function.comp_def]
      have e2 : ∀ ρ' ∈ (PMF.uniformOfFinset (cons (step s (A h) tr)) (hcons _)).support,
          realRun M fuel O A T (enc (step s (A h) tr) ρ').1 (enc (step s (A h) tr) ρ').2
            (h ++ [((enc (step s (A h) tr) ρ').1 0, tr)]) =
          realRun M fuel O A T (enc (step s (A h) tr) ρ').1 (enc (step s (A h) tr) ρ').2
            (h ++ [(dat s (A h).addr, tr)]) := by
        intro ρ' hρ'
        rw [hans s (A h) tr ρ' hs htrV (by simpa [PMF.mem_support_uniformOfFinset_iff] using hρ')]
      rw [bind_congr_supp _ _ _ e2, ih _ _ (hInv s (A h) tr hs htrV), hpub, hdat s (A h) tr hs htrV]
      rfl
  intro O A T
  rw [← key O A T s0 [] hs0]
  have : ∀ ρ ∈ (PMF.uniformOfFinset (cons s0) (hcons s0)).support,
      realRun M fuel O A T (enc s0 ρ).1 (enc s0 ρ).2 [] =
      realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] := by
    intro ρ hρ
    rw [henc0 ρ (by simpa [PMF.mem_support_uniformOfFinset_iff] using hρ)]
  rw [bind_congr_supp _ _ _ this, PMF.bind_const]

theorem idealL_traces (A : Adversary w N) :
    ∀ (T : ℕ) (S : List Trace) (D : Fin N → Word w) (h : Hist w), S.length = T →
      (idealL A T S D h).map (fun x => x.2) = h.map (fun x => x.2) ++ S := by
  intro T
  induction T with
  | zero => intro S D h hS; rw [List.length_eq_zero_iff] at hS; subst hS; simp [idealL]
  | succ T ih =>
    intro S D h hS
    cases S with
    | nil => simp at hS
    | cons x S =>
      simp only [idealL, List.tail_cons, List.headD_cons]
      rw [ih S _ _ (by simpa using hS)]
      simp

section
variable {P : Type} (V : P → Finset Trace) (hV : ∀ p, (V p).Nonempty) (pstep : P → Trace → P)

/-- Support of the simulator: `T` traces, the `i`-th from the public set of the `i`-th public state;
here summarized through a bound `L` on trace lengths depending on a projection `π` of the public
state that evolves by `nx`, and an address bound `B`. -/
theorem simL_supp {τ : Type} (pr : P → τ) (nx : τ → τ) (hnx : ∀ p tr, pr (pstep p tr) = nx (pr p))
    (Ip : P → Prop) (hIp : ∀ p tr, Ip p → tr ∈ V p → Ip (pstep p tr))
    (L : τ → ℕ) (hL : ∀ p, Ip p → ∀ tr ∈ V p, tr.length ≤ L (pr p)) (B : ℕ)
    (hB : ∀ p, Ip p → ∀ tr ∈ V p, ∀ e ∈ tr, e.2 < B) :
    ∀ (T : ℕ) (p : P) (S : List Trace), Ip p → S ∈ (simL V hV pstep T p).support →
      S.length = T ∧ (S.map List.length).sum ≤ ∑ i ∈ Finset.range T, L (nx^[i] (pr p)) ∧
        ∀ tr ∈ S, ∀ e ∈ tr, e.2 < B := by
  intro T
  induction T with
  | zero =>
    intro p S _ hS
    simp only [simL, PMF.support_pure, Set.mem_singleton_iff] at hS
    subst hS; simp
  | succ T ih =>
    intro p S hp hS
    simp only [simL, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hS
    obtain ⟨tr, htr, S', hS', rfl⟩ := hS
    have htrV : tr ∈ V p := by simpa [PMF.mem_support_uniformOfFinset_iff] using htr
    obtain ⟨h1, h2, h3⟩ := ih (pstep p tr) S' (hIp p tr hp htrV) hS'
    refine ⟨by simp [h1], ?_, ?_⟩
    · rw [Finset.sum_range_succ']
      simp only [List.map_cons, List.sum_cons, Function.iterate_zero, id]
      rw [hnx] at h2
      have : ∑ i ∈ Finset.range T, L (nx^[i] (nx (pr p))) = ∑ i ∈ Finset.range T, L (nx^[i + 1] (pr p)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Function.iterate_succ_apply]
      rw [this] at h2
      have := hL p hp tr htrV
      omega
    · intro x hx e he
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hB p hp x htrV e he
      · exact h3 x hx e he
end

theorem costBound_of_sim (M : Machine w K) (fuel : ℕ)
    {St Hid P : Type} (enc : St → Hid → Regs w K × Mem w)
    (cons : St → Finset Hid) (hcons : ∀ s, (cons s).Nonempty)
    (Inv : St → Prop) (dat : St → Fin N → Word w)
    (pub : St → P) (V : P → Finset Trace) (hV : ∀ p, (V p).Nonempty)
    (step : St → Req w N → Trace → St) (pstep : P → Trace → P)
    (s0 : St) (hs0 : Inv s0)
    (henc0 : ∀ ρ ∈ cons s0, enc s0 ρ = ((fun _ => Word.zero w), (fun _ => Word.zero w)))
    (hdat0 : dat s0 = fun _ => Word.zero w)
    (hpub : ∀ s q tr, pub (step s q tr) = pstep (pub s) tr)
    (hInv : ∀ s q tr, Inv s → tr ∈ V (pub s) → Inv (step s q tr))
    (hdat : ∀ s q tr, Inv s → tr ∈ V (pub s) →
      dat (step s q tr) = if q.isWrite then Function.update (dat s) q.addr q.data else dat s)
    (hans : ∀ s q tr ρ', Inv s → tr ∈ V (pub s) → ρ' ∈ cons (step s q tr) →
      (enc (step s q tr) ρ').1 0 = dat s q.addr)
    (hstep : ∀ (O : Oracle w) s (q : Req w N), Inv s →
      (PMF.uniformOfFinset (cons s) (hcons s)).bind
          (fun ρ => M.run O fuel (setIn (enc s ρ).1 q.encode) (enc s ρ).2) =
        (PMF.uniformOfFinset (V (pub s)) (hV _)).bind fun tr =>
          (PMF.uniformOfFinset (cons (step s q tr)) (hcons _)).map fun ρ' =>
            some ((enc (step s q tr) ρ').1, (enc (step s q tr) ρ').2, tr))
    {τ : Type} (pr : P → τ) (nx : τ → τ) (hnx : ∀ p tr, pr (pstep p tr) = nx (pr p))
    (Ip : P → Prop) (hIp0 : Ip (pub s0)) (hIp : ∀ p tr, Ip p → tr ∈ V p → Ip (pstep p tr))
    (L : τ → ℕ) (hL : ∀ p, Ip p → ∀ tr ∈ V p, tr.length ≤ L (pr p)) (B : ℕ)
    (hB : ∀ p, Ip p → ∀ tr ∈ V p, ∀ e ∈ tr, e.2 < B)
    (C : ℕ → ℝ) (hCT : ∀ T, ((∑ i ∈ Finset.range T, L (nx^[i] (pr (pub s0))) : ℕ) : ℝ) ≤ C T) :
    CostBound N M fuel C B := by
  intro O A T h hh
  rw [realRun_sim M fuel enc cons hcons Inv dat pub V hV step pstep s0 hs0 henc0 hdat0 hpub hInv hdat hans hstep
    O A T] at hh
  rw [PMF.support_map] at hh
  obtain ⟨S, hS, hSh⟩ := hh
  simp only [Option.some.injEq] at hSh
  subst hSh
  obtain ⟨h1, h2, h3⟩ := simL_supp V hV pstep pr nx hnx Ip hIp L hL B hB T (pub s0) S hIp0 hS
  have htr := idealL_traces A T S (dat s0) [] h1
  simp only [List.map_nil, List.nil_append] at htr
  constructor
  · have hm : (idealL A T S (dat s0) []).map (fun x => x.2.length) = S.map List.length := by
      rw [show (fun x : Word w × Trace => x.2.length) = List.length ∘ (fun x => x.2) from rfl, ← List.map_map, htr]
    have e : ((idealL A T S (dat s0) []).map fun x => (x.2.length : ℝ)).sum =
        ((((idealL A T S (dat s0) []).map fun x => x.2.length).sum : ℕ) : ℝ) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    rw [e, hm]
    calc (((S.map List.length).sum : ℕ) : ℝ) ≤ ((∑ i ∈ Finset.range T, L (nx^[i] (pr (pub s0))) : ℕ) : ℝ) := by
          exact_mod_cast h2
      _ ≤ C T := hCT T
  · intro x hx e he
    have : x.2 ∈ S := by rw [← htr]; exact List.mem_map_of_mem hx
    exact h3 x.2 this e he

end PerfORAM

end


-- ===== Solutions.PerfORAM.SecG =====
section

set_option autoImplicit false

/-! # PerfORAM.SecG — U5 (part 1): length and addresses of one access trace -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt Finset EmbedR

variable {w N D K : ℕ}

theorem trL_len (s : St w N D K) (v : ℕ → ℕ) : (trL s v).length = 74 + D * (nL s * 145 + 72) := by
  unfold trL rootT
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil,
    List.length_flatMap, pT_len, uT]
  simp [List.map_const', List.sum_replicate]

theorem prog_len (t : ℕ) (top : Bool) :
    (prog (w := w) D K t top).length = 74 + D * ((FL K t top).length * 145 + 72) := by
  unfold prog rootP probeP unitP
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil,
    List.length_flatMap, List.length_singleton]
  simp [List.map_const', List.sum_replicate]

theorem FL_len (t : ℕ) (top : Bool) : (FL K t top).length ≤ K := by
  unfold FL
  exact (List.length_filter_le _ _).trans (by simp)

theorem age_lt' (t k : ℕ) (ht : t < 2 ^ (K - 1)) (hk : 1 ≤ k) (hkK : k ≤ K) : age K t k < 2 ^ (k - 1) := by
  unfold age
  split_ifs with h
  · exact Nat.mod_lt _ (by positivity)
  · have : k = K := by omega
    subst this; exact ht

/-- Addresses of the lookup trace lie below `Qb`. -/
theorem trL_addr (s : St w N D K) (v : ℕ → ℕ) (ht : s.t < 2 ^ (K - 1))
    (hv : ∀ n, n < D * nL s → v n < D * 2 ^ kN s n) : ∀ e ∈ trL s v, e.2 < Qb D K := by
  have hdp := dp_gt (D := D) (K := K)
  have hQ : Qb D K = dpB D K (K + 1) := rfl
  intro e he
  unfold trL at he
  rw [List.mem_append] at he
  rcases he with he | he
  · unfold rootT at he
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at he
    have : lvB D 1 ≤ dpB D K 1 := by have := lvB_mono (D := D) (show 1 ≤ K + 1 by omega); omega
    have := dpB_mono' (D := D) (K := K) (show 1 ≤ K + 1 by omega)
    have h3 := lvB_one (D := D)
    unfold Rt Ub at *
    rcases he with ⟨i, hi, rfl⟩ | rfl | rfl <;> simp only <;> omega
  · rw [List.mem_flatMap] at he
    obtain ⟨j0, hjd, he⟩ := he
    rw [List.mem_range'_1] at hjd
    rw [List.mem_append] at he
    rcases he with he | he
    · rw [List.mem_flatMap] at he
      obtain ⟨n, hn, he⟩ := he
      rw [List.mem_range'_1] at hn
      have hnr : n < D * nL s := by
        have := Nat.mul_le_mul_right (nL s) (show j0 + 1 ≤ D by omega)
        rw [Nat.add_mul, one_mul] at this; omega
      have hk : 1 ≤ kN s n ∧ kN s n ≤ K := kN_le s ⟨n, hnr⟩
      have hvn := hv n hnr
      have hjd' : Abs.jd s n < D := jd_lt s ⟨n, hnr⟩
      have hage := age_lt' (K := K) s.t (kN s n) ht hk.1 hk.2
      have hm1 := lvB_mono (D := D) (show kN s n + 1 ≤ K + 1 by omega)
      have hm2 := dpB_mono' (D := D) (K := K) (show kN s n + 1 ≤ K + 1 by omega)
      have hs1 := lvB_succ (D := D) (kN s n)
      have hs2 := dpB_succ (D := D) (K := K) (kN s n) hk.1
      have hpk : 2 ^ kN s n = 2 * 2 ^ (kN s n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hda : D * age K s.t (kN s n) + Abs.jd s n < D * 2 ^ kN s n := by
        have : D * age K s.t (kN s n) + D ≤ D * 2 ^ (kN s n - 1) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hage
        rw [hpk]; nlinarith
      have hlv : lvB D (K + 1) < dpB D K 1 := hdp
      have hd1 := dpB_mono' (D := D) (K := K) (show 1 ≤ kN s n by omega)
      unfold pT at he
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at he
      rcases he with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · simp only; omega
      · simp only
        have : 72 * v n + i < 72 * (D * 2 ^ kN s n) := by omega
        omega
      · simp only
        have : 72 * v n + i < 72 * (D * 2 ^ kN s n) := by omega
        omega
    · unfold uT at he
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he
      simp only
      have h3 := lvB_one (D := D)
      have := lvB_mono (D := D) (show 1 ≤ K + 1 by omega)
      have := dpB_mono' (D := D) (K := K) (show 1 ≤ K + 1 by omega)
      have : 72 * (D - 1 - j0) + i < 72 * D := by omega
      omega

section
variable (hC : CompactStmt)

/-- Length bound of one access trace, by counter and top flag. -/
noncomputable def Lf (D K : ℕ) (x : ℕ × Bool) : ℕ :=
  74 + D * ((FL K x.1 x.2).length * 145 + 72) + 2 * OblivCircuit.Circuit.cost (rbc (w := w) hC D K (jOf K x.1))

theorem VF_len (p : PubT K) : ∀ tr ∈ VF w N D K hC p, tr.length ≤ Lf (w := w) hC D K (p.1, p.2.1) := by
  classical
  intro tr htr
  unfold VF at htr
  split_ifs at htr with hne
  · unfold Vp at htr
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp htr
    unfold Tp Lf
    rw [List.length_append, trL_len, circTrace_length]
    rfl
  · rw [Finset.mem_singleton] at htr; subst htr; simp

theorem jOf_range (hK : 1 ≤ K) (t : ℕ) (ht : t < 2 ^ (K - 1)) : 1 ≤ jOf K t ∧ jOf K t ≤ K := by
  by_cases h : t + 1 = 2 ^ (K - 1)
  · rw [jOf_top t h]
    omega
  · have := jOf_facts (K := K) t ht h; omega

theorem circ_addr (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K) (hRb : RbCond (w := w) D K j) :
    ∀ e ∈ circTrace (rbc (w := w) hC D K j), e.2 < memEnd D K := by
  intro e he
  obtain ⟨-, -, -, -, haddr, -⟩ := Run.rbc_spec hC j hRb
  unfold circTrace at he
  obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp he
  unfold gateTrace at he
  have hpk : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hjK
  have hnK : D * 2 ^ j ≤ nK D K := Nat.mul_le_mul_left _ hpk
  have hd := dpB_mono' (D := D) (K := K) (show j + 1 ≤ K + 1 by omega)
  have hds := dpB_succ (D := D) (K := K) j hj1
  have hQ : Qb D K = dpB D K (K + 1) := rfl
  have hQ0 : 0 < Qb D K := by unfold Qb dpB DPb W3b Wb lvB Ub; omega
  have key : ∀ i, i < g.k → addrN g i < memEnd D K := by
    intro i hi
    unfold addrN; rw [dif_pos hi]
    rcases haddr g hg ⟨i, hi⟩ with h0 | ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h0]; unfold memEnd; omega
    · simp only [RLj] at h2; unfold memEnd; omega
    · simp only [RLj, sR] at h2; unfold memEnd
      have : 2 ^ 1000 * 72 * (D * 2 ^ j) ≤ 2 ^ 1000 * 72 * nK D K := Nat.mul_le_mul_left _ hnK
      omega
  simp only [List.mem_append, List.mem_map, List.mem_range] at he
  rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact key i hi

theorem VF_addr (hK : 1 ≤ K) (hRb : ∀ j, 1 ≤ j → j ≤ K → RbCond (w := w) D K j) (p : PubT K) (hp : p.1 < 2 ^ (K - 1)) :
    ∀ tr ∈ VF w N D K hC p, ∀ e ∈ tr, e.2 < memEnd D K := by
  classical
  intro tr htr e he
  unfold VF at htr
  split_ifs at htr with hne
  · unfold Vp at htr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp htr
    unfold Tp at he
    rw [List.mem_append] at he
    rcases he with he | he
    · have hlt := trL_addr (sP (w := w) (N := N) (D := D) p) _ hp (fun n hn => ?_) e he
      · unfold memEnd; omega
      · unfold extV; rw [dif_pos (show n < Abs.r (sP (w := w) (N := N) (D := D) p) from hn)]
        unfold VpubP at hv
        have h1 := (Finset.mem_filter.mp hv).1
        rw [Fintype.mem_piFinset] at h1
        have h2 := h1 ⟨n, hn⟩
        rw [Finset.mem_range] at h2
        unfold nn at h2; rw [kk_val] at h2; exact h2
    · obtain ⟨h1, h2⟩ := jOf_range hK p.1 hp
      exact circ_addr hC _ h1 h2 (hRb _ h1 h2) e he
  · rw [Finset.mem_singleton] at htr; subst htr; simp at he
end

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.SecH =====
section

set_option autoImplicit false

/-! # PerfORAM.SecH — U5 (part 2): cost and space of the large-`N` machine -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt Finset EmbedR

variable {w N D K : ℕ}

def nxF (K : ℕ) (x : ℕ × Bool) : ℕ × Bool := (tNext K x.1, topNext K x.1 x.2)

theorem tNext_lt (t : ℕ) (ht : t < 2 ^ (K - 1)) : tNext K t < 2 ^ (K - 1) := by
  unfold tNext; split_ifs <;> omega

section
variable (hC : CompactStmt)

theorem cost_bound {fuel : ℕ} (P : PH hC w N D K fuel) (C : ℕ → ℝ)
    (hCT : ∀ T, ((∑ i ∈ Finset.range T, Lf (w := w) hC D K ((nxF K)^[i] (0, false)) : ℕ) : ℝ) ≤ C T)
    (B : ℕ) (hB : memEnd D K ≤ B) :
    CostBound N (M (w := w) hC D K) fuel C B := by
  classical
  refine costBound_of_sim (M hC D K) fuel encF consF (fun x => consS_nonempty _ _) InvF
    (fun x => x.s.dat) pubF (VF w N D K hC) (VF_ne hC) (stepF hC) (pstepF w N D K hC) (FS0 w N D K)
    ⟨inv_s0, unrev_s0, datI_s0, fun _ => rfl⟩ ?_ rfl (pub_step hC) (fun x q tr hx htr => inv_stepF hC P x q tr hx htr)
    (fun x q tr _ _ => rfl) ?_ (fun O x q hx => hstep_F hC P O x hx q)
    (fun p => (p.1, p.2.1)) (nxF K) (fun p tr => rfl)
    (fun p => p.1 < 2 ^ (K - 1)) (by show 0 < 2 ^ (K - 1); positivity)
    (fun p tr hp _ => tNext_lt p.1 hp)
    (Lf (w := w) hC D K) (fun p _ tr htr => VF_len hC p tr htr) B
    (fun p hp tr htr e he => lt_of_lt_of_le (VF_addr hC (by have := P.hK; omega) P.hRb p hp tr htr e he) hB)
    C hCT
  · intro ρ _
    show (encR 0 false false (Word.zero w), encM (s0 w N D K) false ρ) = _
    rw [encR_zero, encM_s0]
  · intro x q tr ρ' _ _ _
    unfold encF stepF encR
    simp
end

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.Sched =====
section

/-! # PerfORAM.Sched — amortization over the binary-counter rebuild schedule

Access `t ≥ 1` rebuilds level `min(ν₂ t, K-1) + 1`. A level-`j` rebuild of cost `2^j · g j`
then costs at most `T · Σ_{j<K} g j` over `T` accesses, in every run. -/

namespace PerfORAM

/-- Number of multiples of `d > 0` in `[1, T]`. -/
theorem card_multiples_Icc (d T : ℕ) :
    ((Finset.Icc 1 T).filter fun t => d ∣ t).card = T / d := by
  rw [← Nat.card_multiples T d]
  refine Finset.card_bij (fun t _ => t - 1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at ht ⊢
    refine ⟨by omega, ?_⟩
    rw [show t - 1 + 1 = t by omega]; exact ht.2
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at he
    exact ⟨e + 1, by simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, he.2⟩, by simp⟩

/-- The rebuilt level index (minus one) of access `t`. -/
def lvl (K t : ℕ) : ℕ := min (padicValNat 2 t) (K - 1)

theorem pow_lvl_dvd (K t : ℕ) (ht : t ≠ 0) : 2 ^ lvl K t ∣ t :=
  (pow_dvd_pow 2 (min_le_left _ _)).trans pow_padicValNat_dvd

theorem lvl_lt (K t : ℕ) (hK : 0 < K) : lvl K t < K := by
  unfold lvl; have := min_le_right (padicValNat 2 t) (K - 1); omega

/-- **Amortization.** -/
theorem sum_sched (K T : ℕ) (hK : 0 < K) (g : ℕ → ℕ) :
    ∑ t ∈ Finset.Icc 1 T, 2 ^ lvl K t * g (lvl K t) ≤ T * ∑ j ∈ Finset.range K, g j := by
  classical
  have hsplit : ∑ t ∈ Finset.Icc 1 T, 2 ^ lvl K t * g (lvl K t) =
      ∑ j ∈ Finset.range K, ∑ t ∈ (Finset.Icc 1 T).filter (fun t => lvl K t = j), 2 ^ j * g j := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun t _ => Finset.mem_range.mpr (lvl_lt K t hK))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_const, smul_eq_mul]
  have hsub : (Finset.Icc 1 T).filter (fun t => lvl K t = j) ⊆
      (Finset.Icc 1 T).filter (fun t => 2 ^ j ∣ t) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨ht1, ?_⟩
    rw [← ht2]; exact pow_lvl_dvd K t (by simp at ht1; omega)
  have hc := (Finset.card_le_card hsub).trans_eq (card_multiples_Icc (2 ^ j) T)
  calc _ ≤ (T / 2 ^ j) * (2 ^ j * g j) := Nat.mul_le_mul_right _ hc
    _ = (T / 2 ^ j * 2 ^ j) * g j := by ring
    _ ≤ T * g j := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

end PerfORAM

end


-- ===== Solutions.PerfORAM.SecI =====
section

set_option autoImplicit false

/-! # PerfORAM.SecI — U5 (part 3): the amortized cost of the schedule -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt Finset EmbedR

variable {w N D K : ℕ}

theorem iter_fst (i : ℕ) (b : Bool) : ((nxF K)^[i] (0, b)).1 = i % 2 ^ (K - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    show tNext K ((nxF K)^[i] (0, b)).1 = _
    rw [ih]
    unfold tNext
    have hM : 0 < 2 ^ (K - 1) := by positivity
    have hlt : i % 2 ^ (K - 1) < 2 ^ (K - 1) := Nat.mod_lt _ hM
    have e : (i + 1) % 2 ^ (K - 1) = (i % 2 ^ (K - 1) + 1) % 2 ^ (K - 1) := by
      rw [Nat.add_mod, Nat.add_mod (i % 2 ^ (K - 1)) 1, Nat.mod_mod]
    rw [e]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem v2_eq (m a : ℕ) (hm : m ≠ 0) (h1 : 2 ^ a ∣ m) (h2 : ¬ 2 ^ (a + 1) ∣ m) : padicValNat 2 m = a := by
  have e1 := (padicValNat_dvd_iff_le (p := 2) hm).mp h1
  have e2 : ¬ a + 1 ≤ padicValNat 2 m := fun h => h2 ((padicValNat_dvd_iff_le (p := 2) hm).mpr h)
  omega

theorem jOf_lvl (hK : 1 ≤ K) (i : ℕ) : jOf K (i % 2 ^ (K - 1)) = lvl K (i + 1) + 1 := by
  set M := 2 ^ (K - 1) with hM
  have hM0 : 0 < M := by positivity
  set t := i % M with ht
  have htM : t < M := Nat.mod_lt _ hM0
  have hdec : i + 1 = M * (i / M) + (t + 1) := by have := Nat.div_add_mod i M; omega
  have hdvd : ∀ a, a ≤ K - 1 → (2 ^ a ∣ i + 1 ↔ 2 ^ a ∣ t + 1) := by
    intro a ha
    have hMa : 2 ^ a ∣ M * (i / M) := Dvd.dvd.mul_right (pow_dvd_pow 2 ha) _
    rw [hdec]; exact (Nat.dvd_add_right hMa)
  unfold lvl
  by_cases h : t + 1 = M
  · rw [jOf_top t h]
    have : 2 ^ (K - 1) ∣ i + 1 := (hdvd (K - 1) le_rfl).mpr (by rw [h])
    have := (padicValNat_dvd_iff_le (p := 2) (show i + 1 ≠ 0 by omega)).mp this
    rw [min_eq_right this]; omega
  · have hK2 : 2 ≤ K := by
      by_contra hc
      have : K = 1 := by omega
      subst this; simp [hM] at htM; omega
    obtain ⟨h1, h2, h3, h4⟩ := jOf_facts (K := K) t htM h
    have hv : padicValNat 2 (i + 1) = jOf K t - 1 := by
      apply v2_eq _ _ (by omega)
      · exact (hdvd _ (by omega)).mpr h3
      · rw [show jOf K t - 1 + 1 = jOf K t by omega]
        intro hc; exact h4 ((hdvd _ (by omega)).mp hc)
    rw [hv, min_eq_left (by omega)]; omega


/-- Per-level cost scale. -/
def gC (D l : ℕ) : ℕ := 2 ^ 1012 * D * (Nat.clog 2 D + l + 4)

theorem gC_mono (D : ℕ) {a b : ℕ} (h : a ≤ b) : gC D a ≤ gC D b := by
  unfold gC; exact Nat.mul_le_mul_left _ (by omega)

section
variable (hC : CompactStmt)

theorem cost_j (hD : 1 ≤ D) (j : ℕ) (h : RbCond (w := w) D K j) :
    OblivCircuit.Circuit.cost (rbc (w := w) hC D K j) ≤ 2 ^ j * gC D j := by
  obtain ⟨-, -, hc, -⟩ := Run.rbc_spec (D := D) (K := K) hC j h
  have eW : (RLj D K j).nW = 2 * (D * 2 ^ j) + 1 := rfl
  have eP : (RLj D K j).DPhi - (RLj D K j).DPlo = D * (2 ^ j - 2) := by
    show dpB D K j - DPb D K = _; unfold dpB; omega
  rw [eW, eP] at hc
  set c := Nat.clog 2 D
  set x := 2 ^ j with hx
  have hx1 : 1 ≤ x := Nat.one_le_two_pow
  have hDc : D ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) D
  have hy : 1 ≤ D * x := Nat.mul_le_mul hD hx1
  have hcl : Nat.clog 2 (2 * (D * x) + 1) ≤ c + j + 2 := by
    apply Nat.clog_le_of_le_pow
    have : D * x ≤ 2 ^ c * x := Nat.mul_le_mul_right _ hDc
    have e : 2 ^ (c + j + 2) = 4 * (2 ^ c * x) := by rw [hx, pow_add, pow_add]; ring
    omega
  have h1 : (2 * (D * x) + 1 + 1) * (Nat.clog 2 (2 * (D * x) + 1) + 1) ≤ (4 * (D * x)) * (c + j + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : D * (x - 2) ≤ D * x := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h3 : D * x ≤ 2 ^ 1010 * ((4 * (D * x)) * 1) := by
    rw [Nat.mul_one]
    exact le_trans (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 4)) (Nat.le_mul_of_pos_left _ (by positivity))
  calc OblivCircuit.Circuit.cost (rbc (w := w) hC D K j)
      ≤ 2 ^ 1010 * ((4 * (D * x)) * (c + j + 3)) + 2 ^ 1010 * ((4 * (D * x)) * 1) := by
        have := Nat.mul_le_mul_left (2 ^ 1010) h1; omega
    _ = x * gC D j := by show _ = x * (2 ^ 1012 * D * (c + j + 4)); rw [show (2:ℕ) ^ 1012 = 2 ^ 1010 * 4 by rw [show 1012 = 1010 + 2 from rfl, pow_add]; norm_num]; ring

theorem sum_shift (f : ℕ → ℕ) (T : ℕ) : ∑ i ∈ Finset.range T, f (i + 1) = ∑ t ∈ Finset.Icc 1 T, f t := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

theorem sum_L {fuel : ℕ} (P : PH hC w N D K fuel) (T : ℕ) :
    ∑ i ∈ Finset.range T, Lf (w := w) hC D K ((nxF K)^[i] (0, false)) ≤
      T * (74 + D * (K * 145 + 72)) + 4 * (T * ∑ j ∈ Finset.range K, gC D (j + 1)) := by
  have hK1 : 0 < K := by have := P.hK; omega
  have hterm : ∀ i, Lf (w := w) hC D K ((nxF K)^[i] (0, false)) ≤
      (74 + D * (K * 145 + 72)) + 4 * (2 ^ lvl K (i + 1) * gC D (lvl K (i + 1) + 1)) := by
    intro i
    unfold Lf
    rw [iter_fst, jOf_lvl (by omega)]
    have hl := lvl_lt K (i + 1) hK1
    have hc := cost_j (w := w) (K := K) hC P.hD (lvl K (i + 1) + 1) (P.hRb _ (by omega) (by omega))
    have hF : D * ((FL K (i % 2 ^ (K - 1)) ((nxF K)^[i] (0, false)).2).length * 145 + 72) ≤ D * (K * 145 + 72) :=
      Nat.mul_le_mul_left _ (by have := FL_len (K := K) (i % 2 ^ (K - 1)) ((nxF K)^[i] (0, false)).2; omega)
    rw [pow_succ] at hc
    have e : 2 ^ lvl K (i + 1) * 2 * gC D (lvl K (i + 1) + 1) = 2 * (2 ^ lvl K (i + 1) * gC D (lvl K (i + 1) + 1)) := by ring
    omega
  calc ∑ i ∈ Finset.range T, Lf (w := w) hC D K ((nxF K)^[i] (0, false))
      ≤ ∑ i ∈ Finset.range T, ((74 + D * (K * 145 + 72)) + 4 * (2 ^ lvl K (i + 1) * gC D (lvl K (i + 1) + 1))) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = T * (74 + D * (K * 145 + 72)) + 4 * ∑ t ∈ Finset.Icc 1 T, 2 ^ lvl K t * gC D (lvl K t + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_shift (fun t => 2 ^ lvl K t * gC D (lvl K t + 1))]
        simp
    _ ≤ _ := by
        have := sum_sched K T hK1 (fun j => gC D (j + 1))
        omega
end

theorem sum_gC (D K : ℕ) : ∑ j ∈ Finset.range K, gC D (j + 1) ≤ K * gC D K := by
  have := Finset.sum_le_card_nsmul (Finset.range K) (fun j => gC D (j + 1)) (gC D K)
    (fun j hj => gC_mono D (by have := Finset.mem_range.mp hj; omega))
  simpa using this

theorem clog_le_self (D : ℕ) : Nat.clog 2 D ≤ D :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

theorem arith (D K L : ℕ) (hD : D ≤ L) (hK : K ≤ L + 2) :
    74 + D * (K * 145 + 72) + 4 * (K * gC D K) ≤ 2 ^ 1100 * (L + 1) ^ 3 := by
  set u := L + 1 with hu
  have hu1 : 1 ≤ u := by omega
  have hc : Nat.clog 2 D ≤ u := by have := clog_le_self D; omega
  set E : ℕ := 2 ^ 1012 with hE
  have hE436 : 436 ≤ E := by rw [hE]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 9 ≤ 1012 by norm_num))
  have h2100 : (2 : ℕ) ^ 1100 = 2 ^ 88 * E := by rw [hE, ← pow_add]
  have s1 : K * gC D K ≤ (2 * u) * (E * u * (7 * u)) := by
    unfold gC
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
  have s2 : D * (K * 145 + 72) ≤ u * (2 * u * 145 + 72) := Nat.mul_le_mul (by omega) (by omega)
  have e1 : u * (2 * u * 145 + 72) = 290 * (u * u) + 72 * u := by ring
  have e2 : (2 * u) * (E * u * (7 * u)) = 14 * (E * (u * u * u)) := by ring
  have e3 : u ^ 3 = u * u * u := by ring
  have q1 : u ≤ u * u := Nat.le_mul_of_pos_left _ hu1
  have q2 : u * u ≤ u * u * u := Nat.le_mul_of_pos_right _ hu1
  have q3 : 436 * (u * u * u) ≤ E * (u * u * u) := Nat.mul_le_mul_right _ hE436
  have q4 : 57 * (E * (u * u * u)) ≤ 2 ^ 88 * (E * (u * u * u)) :=
    Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 6 ≤ 88 by norm_num)))
  rw [h2100, e3, show 2 ^ 88 * E * (u * u * u) = 2 ^ 88 * (E * (u * u * u)) by ring]
  omega

theorem memEnd_le (D K Y : ℕ) (hX : D * 2 ^ K ≤ Y) : memEnd D K ≤ 2 ^ 1008 * Y + 600 := by
  have e1 : D * 2 ^ (K + 1) = 2 * (D * 2 ^ K) := by rw [pow_succ]; ring
  have a1 : D * (2 ^ (K + 1) - 1) ≤ 2 * (D * 2 ^ K) := e1 ▸ Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have a2 : D * (2 ^ (K + 1) - 2) ≤ 2 * (D * 2 ^ K) := e1 ▸ Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h1 : 2 ^ 1000 * 72 * (D * 2 ^ K) ≤ 2 ^ 1000 * 72 * Y := Nat.mul_le_mul_left _ hX
  have h2 : 2 ^ 1000 * 72 * Y + 434 * Y ≤ 2 ^ 1008 * Y := by
    have : 2 ^ 1000 * 72 + 434 ≤ 2 ^ 1008 := by
      rw [show (2:ℕ) ^ 1008 = 2 ^ 1000 * 256 by rw [show 1008 = 1000 + 8 from rfl, pow_add]; norm_num]
      have : 434 ≤ 2 ^ 1000 * 184 := le_trans (by norm_num) (Nat.mul_le_mul_right 184 (Nat.pow_le_pow_right (by norm_num) (show 2 ≤ 1000 by norm_num)))
      omega
    have := Nat.mul_le_mul_right Y this
    rw [Nat.add_mul] at this; exact this
  unfold memEnd Qb dpB DPb W3b Wb lvB nK Ub
  omega

end PerfORAM.RbE

end


-- ===== Solutions.PerfORAM.Params =====
section

/-! # PerfORAM.Params — sizes of design U (heap-numbered block tree)

* `Bw = 64` data words per depth-0 block; `N0 = ⌈N/64⌉` depth-0 blocks.
* Complete binary tree of height `D = ⌈log₂ N0⌉`, heap ids: root `1`, children of `i` are `2i, 2i+1`,
  depth-0 block of address `a` is `2^D + a / 64`. Non-root ids lie in `[2, 2^(D+1))`.
* `U = D` blocks per access (depths `0..D-1`); levels `k = 1..K`, `n k = U·2^k` slots,
  `K = D + 2 - log₂ U`, so `U·2^(K-1) ≥ 2^(D+1)` (every live block fits in level `K`) and
  `U·2^K < 2^(D+3)`. -/

namespace PerfORAM.Params

def Bw : ℕ := 64
def N0 (N : ℕ) : ℕ := (N + 63) / 64
def D (N : ℕ) : ℕ := Nat.clog 2 (N0 N)
def U (N : ℕ) : ℕ := D N
def K (N : ℕ) : ℕ := D N + 2 - Nat.log 2 (U N)
def n (N k : ℕ) : ℕ := U N * 2 ^ k

theorem N0_le (N : ℕ) : 64 * N0 N ≤ N + 63 := by unfold N0; omega
theorem N0_ge (N : ℕ) : N ≤ 64 * N0 N := by unfold N0; omega

theorem pow_D_ge (N : ℕ) : N0 N ≤ 2 ^ D N := Nat.le_pow_clog (by norm_num) _

theorem pow_D_lt (N : ℕ) (h : 2 ≤ N0 N) : 2 ^ D N < 2 * N0 N := by
  have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < N0 N by omega)
  have hD : 0 < D N := Nat.clog_pos (by norm_num) (by omega)
  unfold D at hD ⊢
  calc 2 ^ Nat.clog 2 (N0 N) = 2 * 2 ^ (Nat.clog 2 (N0 N)).pred := by
        rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hD).symm
    _ < 2 * N0 N := by omega

theorem large_N0 (N : ℕ) (hN : 2 ^ 1099 < N) : 2 ^ 1093 ≤ N0 N := by
  have := N0_ge N
  have h : (2:ℕ) ^ 1099 = 64 * 2 ^ 1093 := by rw [show 1099 = 6 + 1093 by rfl, pow_add]; norm_num
  omega

theorem D_ge (N : ℕ) (hN : 2 ^ 1099 < N) : 1093 ≤ D N := by
  have h1 := pow_D_ge N
  have h2 := large_N0 N hN
  by_contra h
  have : 2 ^ D N < 2 ^ 1093 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem log_U_le (N : ℕ) : Nat.log 2 (U N) ≤ D N := by
  unfold U; exact (Nat.log_le_self 2 _)

theorem K_pos (N : ℕ) : 1 ≤ K N := by unfold K; have := log_U_le N; omega

/-- Level `K` holds every non-root block. -/
theorem cap_K (N : ℕ) (hN : 2 ^ 1099 < N) : 2 ^ (D N + 1) ≤ U N * 2 ^ (K N - 1) := by
  have hU : 0 < U N := by unfold U; have := D_ge N hN; omega
  have h1 : 2 ^ Nat.log 2 (U N) ≤ U N := Nat.pow_log_le_self 2 hU.ne'
  have hl := log_U_le N
  have hK : K N - 1 = D N + 1 - Nat.log 2 (U N) := by unfold K; omega
  rw [hK]
  calc 2 ^ (D N + 1) = 2 ^ Nat.log 2 (U N) * 2 ^ (D N + 1 - Nat.log 2 (U N)) := by
        rw [← pow_add]; congr 1; omega
    _ ≤ U N * 2 ^ (D N + 1 - Nat.log 2 (U N)) := Nat.mul_le_mul_right _ h1

/-- The largest level is small. -/
theorem n_K_lt (N : ℕ) (hN : 2 ^ 1099 < N) : n N (K N) < 2 ^ (D N + 3) := by
  have hU : 0 < U N := by unfold U; have := D_ge N hN; omega
  have h1 : U N < 2 ^ (Nat.log 2 (U N) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hl := log_U_le N
  unfold n
  calc U N * 2 ^ K N < 2 ^ (Nat.log 2 (U N) + 1) * 2 ^ K N :=
        Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2 ^ (D N + 3) := by rw [← pow_add]; congr 1; unfold K; omega

theorem pow_D3_le (N : ℕ) (hN : 2 ^ 1099 < N) : 2 ^ (D N + 3) ≤ N / 4 + 64 := by
  have h1 := pow_D_lt N (by have := large_N0 N hN; omega)
  have h2 := N0_le N
  have : 2 ^ (D N + 3) = 8 * 2 ^ D N := by rw [pow_add]; ring
  omega

/-- Every level has fewer than `2^w` slots. -/
theorem n_lt_word (N w k : ℕ) (hN : 2 ^ 1099 < N) (hNw : N < 2 ^ w) (hk : k ≤ K N) : n N k < 2 ^ w := by
  have h1 : n N k ≤ n N (K N) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)
  have := n_K_lt N hN; have := pow_D3_le N hN
  omega

end PerfORAM.Params

end


-- ===== Solutions.PerfORAM.SecJ =====
section

set_option autoImplicit false

/-! # PerfORAM.SecJ — U5 (part 4): parameters `D = Params.D N`, `K = Params.K N` satisfy `PH` -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt Finset EmbedR

theorem sq_lt_pow (n : ℕ) (hn : 20 ≤ n) : 512 * n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have : 512 * (n + 1) ^ 2 ≤ 2 * (512 * n ^ 2) := by nlinarith
    omega

theorem small (D : ℕ) (hD : 1093 ≤ D) : 2 ^ 1012 * (3 * D + 6) ≤ 2 ^ D := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 1012 := ⟨D - 1012, by omega⟩
  rw [pow_add, Nat.mul_comm (2 ^ m)]
  apply Nat.mul_le_mul_left
  have := sq_lt_pow m (by omega)
  nlinarith

/-- Arithmetic facts about the parameters. -/
structure PA (w N D K : ℕ) : Prop where
  hD : 1093 ≤ D
  hK2 : 2 ≤ K
  hKD : K ≤ D + 2
  hX : D * 2 ^ K < 2 ^ (D + 3)
  hP : 2 ^ (D + 3) ≤ N / 4 + 64
  hNbig : 2 ^ 1099 < N
  hNw : N < 2 ^ w
  hcap : 2 ^ (D + 1) ≤ D * 2 ^ (K - 1)
  hN : N ≤ 64 * 2 ^ D

theorem pa_of (w N : ℕ) (hN : 2 ^ 1099 < N) (hNw : N < 2 ^ w) : PA w N (Params.D N) (Params.K N) := by
  have hl := Params.log_U_le N
  have hU : Params.U N = Params.D N := rfl
  refine ⟨Params.D_ge N hN, ?_, ?_, ?_, Params.pow_D3_le N hN, hN, hNw, ?_, ?_⟩
  · unfold Params.K; rw [hU] at hl ⊢; omega
  · unfold Params.K; omega
  · have := Params.n_K_lt N hN; unfold Params.n at this; rw [hU] at this; exact this
  · have := Params.cap_K N hN; rw [hU] at this; exact this
  · have h1 := Params.N0_ge N; have h2 := Params.pow_D_ge N; omega

namespace PA
variable {w N D K : ℕ} (A : PA w N D K)
include A

theorem hw : D + 3 < w := by
  have h1 : 2 ^ (D + 3) < 2 ^ w := by have := A.hP; have := A.hNbig; have := A.hNw; omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1

theorem hw1100 : 1099 < w := by
  have h1 : 2 ^ 1099 < 2 ^ w := by have := A.hNbig; have := A.hNw; omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1

theorem hXw : D * 2 ^ K < 2 ^ w :=
  lt_of_lt_of_le A.hX (Nat.pow_le_pow_right (by norm_num) (by have := A.hw; omega))

theorem hBw : D * 2 ^ K + 4 * 2 ^ (D + 1) + 8 < 2 ^ w := by
  have e : 4 * 2 ^ (D + 1) = 2 ^ (D + 3) := by rw [pow_succ, pow_succ, pow_succ]; ring
  have := A.hX; have := A.hP; have := A.hNbig; have := A.hNw
  omega

theorem nL_lt (j : ℕ) (hj : j ≤ K) : D * 2 ^ j < 2 ^ w :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj)) A.hXw

theorem rbCond (j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K) : RbCond (w := w) D K j := by
  have p1 : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hjK
  have p3 : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
  have p5 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have p6 : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
  refine ⟨RLj_ok D K j hj1 hjK, ?_, by show 0 < 1; norm_num, ?_, A.nL_lt j hjK⟩
  · show D * (2 ^ (j + 1) - 1) ≤ 2 * (D * 2 ^ j) + 1
    rw [p5]
    calc D * (2 * 2 ^ j - 1) ≤ D * (2 * 2 ^ j) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ 2 * (D * 2 ^ j) + 1 := by rw [Nat.mul_left_comm]; omega
  · show dpB D K j + D * 2 ^ j ≤ dpB D K (K + 1)
    unfold dpB
    rw [Nat.add_assoc, ← Nat.mul_add, p6]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem j_le (j : ℕ) (h : RbCond (w := w) D K j) : j ≤ K := by
  by_contra hc
  have h4 := h.2.2.2.1
  change dpB D K j + D * 2 ^ j ≤ dpB D K (K + 1) at h4
  unfold dpB at h4
  have q1 : D * (2 ^ (K + 1) - 2) ≤ D * (2 ^ j - 2) :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) _)
  have q2 : 0 < D * 2 ^ j := Nat.mul_pos (by have := A.hD; omega) (by positivity)
  omega

section
variable (hC : CompactStmt)

theorem cost_lt (j : ℕ) : (rbc (w := w) hC D K j).length ≤ OblivCircuit.Circuit.cost (rbc (w := w) hC D K j) ∧
    OblivCircuit.Circuit.cost (rbc (w := w) hC D K j) < 2 ^ w * 2 ^ w := by
  by_cases h : RbCond (w := w) D K j
  · obtain ⟨-, -, -, hl, -⟩ := Run.rbc_spec (D := D) (K := K) hC j h
    refine ⟨hl, ?_⟩
    have hc := cost_j (w := w) (K := K) hC (by have := A.hD; omega) j h
    have hj := A.j_le j h
    have hcl := clog_le_self D
    have e1 : 2 ^ j * gC D j ≤ (D * 2 ^ K) * (2 ^ 1012 * (3 * D + 6)) := by
      unfold gC
      calc 2 ^ j * (2 ^ 1012 * D * (Nat.clog 2 D + j + 4)) ≤ 2 ^ K * (2 ^ 1012 * D * (3 * D + 6)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hj)
              (Nat.mul_le_mul_left _ (by have := A.hKD; omega))
        _ = (D * 2 ^ K) * (2 ^ 1012 * (3 * D + 6)) := by ring
    have e2 : 2 ^ 1012 * (3 * D + 6) < 2 ^ w :=
      lt_of_le_of_lt (small D A.hD) (Nat.pow_lt_pow_right (by norm_num) (by have := A.hw; omega))
    have e3 : (D * 2 ^ K) * (2 ^ 1012 * (3 * D + 6)) < 2 ^ w * 2 ^ w :=
      Nat.mul_lt_mul'' A.hXw e2
    omega
  · have e : rbc (w := w) hC D K j = [] := by unfold rbc; rw [dif_neg h]
    rw [e]; simp [OblivCircuit.Circuit.cost]

theorem plen (t : ℕ) (top : Bool) : (prog (w := w) D K t top).length < 2 ^ w := by
  rw [prog_len]
  have h1 := FL_len (K := K) t top
  have h2 : D * ((FL K t top).length * 145 + 72) ≤ D * ((D + 2) * 145 + 72) :=
    Nat.mul_le_mul_left _ (by have := A.hKD; omega)
  have h3 := sq_lt_pow D (by have := A.hD; omega)
  have h4 : 2 ^ D < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by have := A.hw; omega)
  have h5 : 74 + D * ((D + 2) * 145 + 72) ≤ 512 * D ^ 2 := by have := A.hD; nlinarith
  omega

/-- The fuel. -/
def fuelOf (w : ℕ) : ℕ := 2 ^ w + 1 + 4 * (2 ^ w * 2 ^ w) + 2

theorem ph : PH hC w N D K (fuelOf w) where
  hD := by have := A.hD; omega
  hK := A.hK2
  hcap := A.hcap
  hBw := A.hBw
  hN := A.hN
  hNw := A.hNw
  hKw := lt_of_le_of_lt (by have := A.hKD; have := A.hw; omega : K ≤ w) Nat.lt_two_pow_self
  hw11 := by have := A.hw1100; omega
  htw := Nat.pow_le_pow_right (by norm_num) (by have := A.hKD; have := A.hw; omega)
  hRb := A.rbCond
  hplen := A.plen
  hclen := fun j => lt_of_le_of_lt (A.cost_lt hC j).1 (A.cost_lt hC j).2
  hfuel := fun t top => by
    have := A.plen t top
    have := A.cost_lt hC (jOf K t)
    unfold fuelOf; omega
end

end PA

end PerfORAM.RbE

end


-- ===== Solutions.OblivRAMLib.ScanORAM =====
section

/-! # Linear-scan ORAM: perfectly secure, `2N` memory accesses per access, for `1 ≤ N < 2^w`.

Registers: `0,1,2` request / answer, `3` phase, `4` loop counter, `5` value read, `6` answer.
After an access the machine sets register `1` to the marker `2^w - 1`, which no request encodes
(addresses are `< N ≤ 2^w - 1`); it halts exactly on marked register files. -/

namespace OblivRAMLib.ScanORAM

open OblivRAM

variable {w : ℕ}

abbrev Rg (w : ℕ) := Regs w 1021

def iP : Fin (1021 + 3) := 3
def iI : Fin (1021 + 3) := 4
def iV : Fin (1021 + 3) := 5
def iA : Fin (1021 + 3) := 6

def one (w : ℕ) : Word w := Word.ofNat w 1
def marker (w : ℕ) : Word w := Word.ofNat w (2 ^ w - 1)

def afterRead (r : Rg w) (v : Word w) : Rg w :=
  Function.update (Function.update r iV v) iP (one w)

def newVal (r : Rg w) : Word w :=
  if (r iI).val = (r 1).val ∧ r 0 = one w then r 2 else r iV

def afterWrite (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update r iA
    (if (r iI).val = (r 1).val then r iV else r iA)) iI (Word.ofNat w ((r iI).val + 1))) iP
    (Word.zero w)

def finalize (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update r 0 (r iA)) 1 (marker w))
    iP (Word.zero w)) iI (Word.zero w)

/-- The linear-scan ORAM machine on `N` logical words stored in cells `0, …, N-1`. -/
def scanM (w N : ℕ) : Machine w 1021 where
  step r :=
    if r 1 = marker w then .halt
    else if r iP = Word.zero w then
      if (r iI).val < N then .read (r iI).val (fun v => afterRead r v)
      else .sample 1 Nat.one_pos (fun _ => finalize r)
    else .write (r iI).val (newVal r) (afterWrite r)

/-- One loop iteration on (registers, memory). -/
def stepPair (p : Rg w × Mem w) : Rg w × Mem w :=
  let r' := afterRead p.1 (p.2 (p.1 iI).val)
  (afterWrite r', Function.update p.2 (r' iI).val (newVal r'))

def st (p : Rg w × Mem w) : ℕ → Rg w × Mem w
  | 0 => p
  | j + 1 => stepPair (st p j)

def scanTrace (N : ℕ) : Trace := (List.range N).flatMap fun j => [(false, j), (true, j)]

theorem scanTrace_length (N : ℕ) : (scanTrace N).length = 2 * N := by
  unfold scanTrace
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ, List.flatMap_append] at ih ⊢; omega

theorem mem_scanTrace {N : ℕ} {e : Bool × ℕ} (he : e ∈ scanTrace N) : e.2 < N := by
  unfold scanTrace at he
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨j, hj, rfl | rfl⟩ := he <;> exact hj

/-! ### Register bookkeeping -/

theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h

theorem one_ne_zero (hw : 1 ≤ w) : one w ≠ Word.zero w := by
  intro h
  have := congrArg Fin.val h
  simp only [one, Word.ofNat, Word.zero] at this
  rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
  omega


section regs
variable (r : Rg w) (v : Word w)

@[simp] theorem afterRead_low (i : Fin (1021 + 3)) (hi : i.val < 3) : afterRead r v i = r i := by
  have h1 : i ≠ iV := fun h => by subst h; simp [iV] at hi
  have h2 : i ≠ iP := fun h => by subst h; simp [iP] at hi
  simp [afterRead, Function.update_of_ne h1, Function.update_of_ne h2]
@[simp] theorem afterRead_I : afterRead r v iI = r iI := by simp [afterRead, iI, iV, iP]
@[simp] theorem afterRead_A : afterRead r v iA = r iA := by simp [afterRead, iA, iV, iP]
@[simp] theorem afterRead_V : afterRead r v iV = v := by simp [afterRead, iV, iP]
@[simp] theorem afterRead_P : afterRead r v iP = one w := by simp [afterRead]

@[simp] theorem afterWrite_low (i : Fin (1021 + 3)) (hi : i.val < 3) : afterWrite r i = r i := by
  have h1 : i ≠ iA := fun h => by subst h; simp [iA] at hi
  have h2 : i ≠ iI := fun h => by subst h; simp [iI] at hi
  have h3 : i ≠ iP := fun h => by subst h; simp [iP] at hi
  simp [afterWrite, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
@[simp] theorem afterWrite_P : afterWrite r iP = Word.zero w := by simp [afterWrite]
@[simp] theorem afterWrite_I : afterWrite r iI = Word.ofNat w ((r iI).val + 1) := by
  simp [afterWrite, iI, iP]
@[simp] theorem afterWrite_A : afterWrite r iA = (if (r iI).val = (r 1).val then r iV else r iA) := by
  simp [afterWrite, iI, iP, iA]

@[simp] theorem finalize_0 : finalize r 0 = r iA := by simp [finalize, iI, iP]
@[simp] theorem finalize_1 : finalize r 1 = marker w := by simp [finalize, iI, iP]
@[simp] theorem finalize_P : finalize r iP = Word.zero w := by simp [finalize, iI, iP]
@[simp] theorem finalize_I : finalize r iI = Word.zero w := by simp [finalize]

end regs

/-! ### One access -/

/-- The logical memory after request `q`. -/
def D' {N : ℕ} (q : Req w N) (D : Fin N → Word w) : Fin N → Word w :=
  if q.isWrite then Function.update D q.addr q.data else D

theorem setIn_low {N : ℕ} (q : Req w N) (r : Rg w) (i : Fin (1021 + 3)) (hi : i.val < 3) :
    setIn r q.encode i = q.encode ⟨i, hi⟩ := by simp [setIn, hi]

theorem ofNat_zero : Word.ofNat w 0 = Word.zero w := by ext; simp [Word.ofNat, Word.zero]


section access

variable {N : ℕ} (hN : N < 2 ^ w) (hN1 : 1 ≤ N)
include hN hN1

theorem w_pos : 1 ≤ w := by
  rcases Nat.eq_zero_or_pos w with rfl | h
  · simp at hN; omega
  · exact h

theorem marker_val : (marker w).val = 2 ^ w - 1 := by
  simp only [marker, Word.ofNat]; exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; omega)

theorem encode_1_ne_marker (q : Req w N) : q.encode 1 ≠ marker w := by
  intro h
  have := congrArg Fin.val h
  rw [marker_val hN hN1] at this
  simp only [Req.encode, Matrix.cons_val_one, Matrix.cons_val_zero, Word.ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem encode_1_val (q : Req w N) : (q.encode 1).val = q.addr := by
  simp only [Req.encode, Matrix.cons_val_one, Matrix.cons_val_zero, Word.ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem encode_0_one (q : Req w N) : q.encode 0 = one w ↔ q.isWrite = true := by
  have hw := w_pos hN hN1
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  cases hq : q.isWrite
  · simp only [Req.encode, Matrix.cons_val_zero, one, hq, Bool.false_eq_true, ↓reduceIte,
      iff_false]
    intro h; have := congrArg Fin.val h; simp [Word.ofNat, Nat.mod_eq_of_lt h1] at this
  · simp [Req.encode, one, hq]

variable (q : Req w N) (r : Rg w) (m : Mem w) (D : Fin N → Word w)

theorem inv (hP : r iP = Word.zero w) (hI : r iI = Word.zero w) (hm : ∀ k : Fin N, m k = D k) :
    ∀ j ≤ N,
      (∀ i : Fin (1021 + 3), i.val < 3 → (st (setIn r q.encode, m) j).1 i = setIn r q.encode i) ∧
      (st (setIn r q.encode, m) j).1 iP = Word.zero w ∧
      (st (setIn r q.encode, m) j).1 iI = Word.ofNat w j ∧
      (st (setIn r q.encode, m) j).1 iA = (if (q.addr : ℕ) < j then D q.addr else r iA) ∧
      (∀ k : Fin N, (st (setIn r q.encode, m) j).2 k = if (k : ℕ) < j then D' q D k else D k) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun i _ => rfl, ?_, ?_, ?_, ?_⟩
    · show setIn r q.encode iP = _
      rw [show setIn r q.encode iP = r iP from by simp [setIn, iP]]; exact hP
    · show setIn r q.encode iI = _
      rw [show setIn r q.encode iI = r iI from by simp [setIn, iI], ofNat_zero]; exact hI
    · simp [st, setIn, iA]
    · intro k; simp [st, hm]
  | succ j ih =>
    intro hj
    obtain ⟨h0, hP', hI', hA', hm'⟩ := ih (by omega)
    set p := st (setIn r q.encode, m) j with hp
    have hjv : (p.1 iI).val = j := by rw [hI']; exact ofNat_val (by omega)
    have h1v : (p.1 1).val = q.addr := by
      rw [h0 1 (by decide), setIn_low q r 1 (by decide)]; exact encode_1_val hN hN1 q
    have h0v : p.1 0 = q.encode 0 := by rw [h0 0 (by decide), setIn_low q r 0 (by decide)]; rfl
    have h2v : p.1 2 = q.data := by rw [h0 2 (by decide), setIn_low q r 2 (by decide)]; rfl
    have hread : p.2 j = D ⟨j, by omega⟩ := by
      have := hm' ⟨j, by omega⟩; simpa using this
    rw [show st (setIn r q.encode, m) (j + 1) = stepPair p from rfl]
    simp only [stepPair, hjv]
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_⟩
    · rw [afterWrite_low _ i hi, afterRead_low _ _ i hi, h0 i hi]
    · simp
    · simp [hjv]
    · simp only [afterWrite_A, afterRead_I, afterRead_low _ _ 1 (by decide), hjv, h1v,
        afterRead_V, afterRead_A, hA', hread]
      by_cases hq : j = q.addr
      · subst hq; simp
      · rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
        · simp [hq, show ¬ (q.addr : ℕ) < j from by omega, show ¬ (q.addr : ℕ) < j + 1 from by omega]
        · simp [hq, show (q.addr : ℕ) < j from by omega, show (q.addr : ℕ) < j + 1 from by omega]
    · intro k
      simp only [afterRead_I, hjv]
      by_cases hk : (k : ℕ) = j
      · have hk' : k = ⟨j, by omega⟩ := Fin.ext hk
        rw [hk, Function.update_self]
        simp only [newVal, afterRead_I, hjv, afterRead_low _ _ 1 (by decide), h1v,
          afterRead_low _ _ 0 (by decide), h0v, afterRead_low _ _ 2 (by decide), h2v, afterRead_V,
          hread, encode_0_one hN hN1, D', show j < j + 1 from by omega, ↓reduceIte]
        rw [hk']
        by_cases hq : j = q.addr
        · have hq' : (⟨j, by omega⟩ : Fin N) = q.addr := Fin.ext hq
          cases hw : q.isWrite <;> simp [hq, hq', hw]
        · have hq' : (⟨j, by omega⟩ : Fin N) ≠ q.addr := fun h => hq (congrArg Fin.val h)
          cases hw : q.isWrite <;> simp [hq, hq', hw]
      · rw [Function.update_of_ne hk, hm' k]
        have : (k : ℕ) < j ↔ (k : ℕ) < j + 1 := by omega
        simp [this]


theorem step_loop (O : Oracle w) (p : Rg w × Mem w) (j : ℕ) (hj : j < N)
    (h1 : p.1 1 ≠ marker w) (hP : p.1 iP = Word.zero w) (hI : (p.1 iI).val = j) :
    DetExec (scanM w N) O p.1 p.2 (stepPair p).1 (stepPair p).2 [(false, j), (true, j)] 2 := by
  have hw := w_pos hN hN1
  have hs1 : (scanM w N).step p.1 = .read (p.1 iI).val (fun v => afterRead p.1 v) := by
    simp [scanM, h1, hP, hI, hj]
  have hs2 : (scanM w N).step (afterRead p.1 (p.2 (p.1 iI).val)) =
      .write (afterRead p.1 (p.2 (p.1 iI).val) iI).val (newVal (afterRead p.1 (p.2 (p.1 iI).val)))
        (afterWrite (afterRead p.1 (p.2 (p.1 iI).val))) := by
    simp [scanM, afterRead_low _ _ 1 (by decide), h1, one_ne_zero hw]
  exact (DetExec.read hs1 (DetExec.write hs2 (DetExec.refl _ _))).cast (by simp [hI]) rfl

theorem access_exec (O : Oracle w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hm : ∀ k : Fin N, m k = D k) :
    DetExec (scanM w N) O (setIn r q.encode) m (finalize (st (setIn r q.encode, m) N).1)
      (st (setIn r q.encode, m) N).2 (scanTrace N) (N * 2 + 1) := by
  have hinv := inv hN hN1 q r m D hP hI hm
  have hloop := DetExec.iter (M := scanM w N) (O := O) (fun j => (st (setIn r q.encode, m) j).1)
    (fun j => (st (setIn r q.encode, m) j).2) (fun j => [(false, j), (true, j)]) 2 N
    (fun j hj => by
      obtain ⟨h0, hP', hI', -, -⟩ := hinv j hj.le
      refine step_loop hN hN1 O _ j hj ?_ hP' (by rw [hI']; exact ofNat_val (by omega))
      rw [h0 1 (by decide), setIn_low q r 1 (by decide)]; exact encode_1_ne_marker hN hN1 q)
  obtain ⟨h0, hP', hI', -, -⟩ := hinv N le_rfl
  have hfin : (scanM w N).step (st (setIn r q.encode, m) N).1 =
      .sample 1 Nat.one_pos (fun _ => finalize (st (setIn r q.encode, m) N).1) := by
    have h1 : (st (setIn r q.encode, m) N).1 1 ≠ marker w := by
      rw [h0 1 (by decide), setIn_low q r 1 (by decide)]; exact encode_1_ne_marker hN hN1 q
    have hIv : ((st (setIn r q.encode, m) N).1 iI).val = N := by
      rw [hI']; exact ofNat_val hN
    simp [scanM, h1, hP', hIv]
  exact (hloop.trans (DetExec.skip hfin (DetExec.refl _ _))).cast (by simp [scanTrace]) (by simp)

theorem finalize_halt (r' : Rg w) : (scanM w N).step (finalize r') = .halt := by
  simp [scanM]

/-- One access: the run is deterministic, answers `D q.addr`, leaves the invariant, and its trace
is `scanTrace N`. -/
theorem access_run (O : Oracle w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hm : ∀ k : Fin N, m k = D k) :
    ∃ r' m', (scanM w N).run O (2 * N + 2) (setIn r q.encode) m = PMF.pure (some (r', m', scanTrace N))
      ∧ r' 0 = D q.addr ∧ r' iP = Word.zero w ∧ r' iI = Word.zero w ∧
      ∀ k : Fin N, m' k = D' q D k := by
  refine ⟨_, _, (access_exec hN hN1 q r m D O hP hI hm).run_eq (finalize_halt hN hN1 _) _ (by omega),
    ?_, by simp, by simp, ?_⟩
  · obtain ⟨-, -, -, hA, -⟩ := inv hN hN1 q r m D hP hI hm N le_rfl
    rw [finalize_0, hA, if_pos q.addr.isLt]
  · obtain ⟨-, -, -, -, hm'⟩ := inv hN hN1 q r m D hP hI hm N le_rfl
    intro k; rw [hm' k, if_pos k.isLt]

end access

section exp

variable {N : ℕ} (hN : N < 2 ^ w) (hN1 : 1 ≤ N)
include hN hN1

theorem realRun_eq (O : Oracle w) (A : Adversary w N) :
    ∀ (T : ℕ) (r : Rg w) (m : Mem w) (h : Hist w) (D : Fin N → Word w),
      r iP = Word.zero w → r iI = Word.zero w → (∀ k : Fin N, m k = D k) →
      realRun (scanM w N) (2 * N + 2) O A T r m h =
        PMF.pure (some (idealRun A (fun _ => scanTrace N) T D h)) := by
  intro T
  induction T with
  | zero => intros; rfl
  | succ T ih =>
    intro r m h D hP hI hm
    obtain ⟨r', m', hrun, h0, hP', hI', hm'⟩ := access_run hN hN1 (A h) r m D O hP hI hm
    rw [realRun_succ, hrun, PMF.pure_bind]
    simp only
    rw [ih r' m' _ (D' (A h) D) hP' hI' hm', h0]
    rfl

theorem realRun_init (O : Oracle w) (A : Adversary w N) (T : ℕ) :
    realRun (scanM w N) (2 * N + 2) O A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] =
      PMF.pure (some (idealRun A (fun _ => scanTrace N) T (fun _ => Word.zero w) [])) :=
  realRun_eq hN hN1 O A T _ _ [] _ rfl rfl (fun _ => rfl)

end exp

theorem idealRun_traces {N : ℕ} (A : Adversary w N) (S : ℕ → Trace) :
    ∀ (T : ℕ) (D : Fin N → Word w) (h : Hist w), ∀ x ∈ idealRun A S T D h, x ∈ h ∨ ∃ i, x.2 = S i := by
  intro T
  induction T with
  | zero => intro D h x hx; exact Or.inl hx
  | succ T ih =>
    intro D h x hx
    simp only [idealRun] at hx
    rcases ih _ _ x hx with hx | hx
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact Or.inl hx
      · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr hx

/-- **Linear-scan ORAM.** For `1 ≤ N < 2^w`: a machine with `1024` registers, fuel `2N+2`, total
cost `2N·T`, addresses `< N`, perfectly secure, and whose real runs do not depend on the oracle. -/
theorem scan_oram (w N : ℕ) (hN1 : 1 ≤ N) (hN : N < 2 ^ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      CostBound N M fuel (fun T => 2 * (N : ℝ) * T) N ∧ StatSecure N M fuel (fun _ => 0) ∧
      ∀ (O O' : Oracle w) (A : Adversary w N) (T : ℕ),
        realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] =
          realRun M fuel O' A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] := by
  refine ⟨scanM w N, 2 * N + 2, ?_, ?_, ?_⟩
  · intro O A T h hh
    rw [realRun_init hN hN1, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hh
    subst hh
    have htr := idealRun_traces A (fun _ => scanTrace N) T (fun _ => Word.zero w) []
    refine ⟨?_, ?_⟩
    · have hmap : ((idealRun A (fun _ => scanTrace N) T (fun _ => Word.zero w) []).map
          fun x => (x.2.length : ℝ)) = List.replicate T (2 * (N : ℝ)) := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp [idealRun_length], ?_⟩
        intro b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        rcases htr x hx with hx | ⟨i, hi⟩
        · simp at hx
        · rw [hi, scanTrace_length]; push_cast; ring
      show _ ≤ 2 * (N : ℝ) * T
      rw [hmap, List.sum_replicate, nsmul_eq_mul]; ring_nf; rfl
    · intro x hx e he
      rcases htr x hx with hx | ⟨i, hi⟩
      · simp at hx
      · rw [hi] at he; exact mem_scanTrace he
  · refine ⟨fun T => PMF.pure (List.replicate T (scanTrace N)), fun A T => ?_⟩
    apply close_of_eq _ le_rfl
    simp only [realExp, realRun_init hN hN1, PMF.bind_const, idealExp, PMF.pure_map]
    congr 2
    apply idealRun_congr
    intro i _ hi
    simp at hi
    simp [List.getD_eq_getElem?_getD, hi]
  · intro O O' A T; rw [realRun_init hN hN1, realRun_init hN hN1]

end OblivRAMLib.ScanORAM

end


-- ===== Solutions.OblivRAMLib.PartialORAM =====
section

/-! Small-`N` cases of `OptORAM.perfect_oram` (with `N < 2^w`) and `OptORAM.optorama`,
from the linear-scan ORAM. -/

namespace OblivRAMLib.PartialORAM

open OblivRAM

theorem two_mul_le_pow (N k : ℕ) (h : N ≤ 2 ^ k) : 2 * (N : ℝ) ≤ 2 ^ (k + 1) := by
  have := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_pow, Nat.cast_two] at this
  rw [pow_succ]; linarith

theorem le_mul_pow (N k a : ℕ) : N ≤ 2 ^ k * (N + a) :=
  (Nat.le_add_right N a).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

/-- `perfect_oram`'s conclusion for `N < 2^w` and `N ≤ 2^1099`. -/
theorem perfect_oram_small (w N : ℕ) (hN : 1 ≤ N) (hNw : N < 2 ^ w) (hsmall : N ≤ 2 ^ 1099) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      CostBound N M fuel (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3)
        (2 ^ 1100 * (N + 1)) ∧
      StatSecure N M fuel (fun _ => 0) := by
  obtain ⟨M, fuel, hc, hs, -⟩ := ScanORAM.scan_oram w N hN hNw
  refine ⟨M, fuel, costBound_mono hc (fun T => ?_) (le_mul_pow N 1100 1), hs⟩
  have h1 : (1 : ℝ) ≤ ((Nat.clog 2 N : ℝ) + 1) ^ 3 :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (Nat.clog 2 N); linarith)
  have h2 : 2 * (N : ℝ) ≤ 2 ^ 1100 := two_mul_le_pow N 1099 hsmall
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  generalize (2 : ℝ) ^ 1100 = B at *
  generalize ((Nat.clog 2 N : ℝ) + 1) ^ 3 = X at *
  clear hsmall hNw hc hs
  have hB : 0 ≤ B := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hT, mul_le_mul_of_nonneg_left h1 (mul_nonneg hB hT)]

/-- `optorama`'s conclusion (verbatim) for `N ≤ 2^1199`. -/
theorem optorama_small (w N lam : ℕ) (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w) (hsmall : N ≤ 2 ^ 1199)
    (err : ℕ → ℝ) (herr : ∀ T, 0 ≤ err T) (C : ℕ → ℝ) (hC : ∀ T : ℕ, 2 * (N : ℝ) * T ≤ C T)
    (S : ℕ) (hS : N ≤ S) :
    ∃ (M : Machine w 1021) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)),
      CostBound N M fuel C S ∧
      (∀ (A : Adversary w N) (T : ℕ), Close (realExp M fuel A T) (idealExp Sim A T) (err T)) ∧
      (∀ (Key : Type) [Fintype Key] [Nonempty Key] (F : Key → Oracle w)
          (A : Adversary w N) (T : ℕ) (E : Set (Option (Hist w))),
        |((realExpPRF F M fuel A T).toOuterMeasure E).toReal
            - ((idealExp Sim A T).toOuterMeasure E).toReal|
          ≤ err T + prfAdv F (red M fuel A T E)) := by
  obtain ⟨M, fuel, hc, ⟨Sim, hs⟩, hind⟩ := ScanORAM.scan_oram w N hN (by omega)
  refine ⟨M, fuel, Sim, costBound_mono hc hC hS, fun A T => close_mono (hs A T) (herr T), ?_⟩
  · intro Key _ _ F A T E
    have hPRF : realExpPRF F M fuel A T = realExp M fuel A T := by
      unfold realExpPRF realExp
      have h0 : ∀ k : Key, realRun M fuel (F k) A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] =
          realRun M fuel (fun _ => Word.zero w) A T (fun _ => Word.zero w)
            (fun _ => Word.zero w) [] := fun k => hind _ _ A T
      have h1 : ∀ O : Oracle w, realRun M fuel O A T (fun _ => Word.zero w) (fun _ => Word.zero w) [] =
          realRun M fuel (fun _ => Word.zero w) A T (fun _ => Word.zero w)
            (fun _ => Word.zero w) [] := fun O => hind _ _ A T
      simp only [h0, h1, PMF.bind_const]
    rw [hPRF, close_zero_eq (hs A T)]
    simp only [sub_self, abs_zero]
    exact add_nonneg (herr T) (abs_nonneg _)

/-- The exact `optorama` statement under the extra hypothesis `N ≤ 2^1199`. -/
theorem optorama_of_small (w N lam : ℕ) (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w)
    (hsmall : N ≤ 2 ^ 1199) :
    ∃ (M : Machine w 1021) (fuel : ℕ) (Sim : ℕ → PMF (List Trace)),
      CostBound N M fuel
        (fun T => (let L : ℝ := Nat.clog 2 N
          let l : ℝ := Nat.log 2 lam
          2 ^ 1200 * (T : ℝ) * (L + L ^ 2 / l ^ 2 + (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1)))
        (2 ^ 1200 * (N + (Nat.log 2 lam) ^ 12)) ∧
      (∀ (A : Adversary w N) (T : ℕ),
        Close (realExp M fuel A T) (idealExp Sim A T)
          (if T ≤ 2 ^ w then
            (T : ℝ) * ((N : ℝ) + 1) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹
          else 1)) ∧
      (∀ (Key : Type) [Fintype Key] [Nonempty Key] (F : Key → Oracle w)
          (A : Adversary w N) (T : ℕ) (E : Set (Option (Hist w))),
        |((realExpPRF F M fuel A T).toOuterMeasure E).toReal
            - ((idealExp Sim A T).toOuterMeasure E).toReal|
          ≤ (if T ≤ 2 ^ w then
            (T : ℝ) * ((N : ℝ) + 1) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹
          else 1) + prfAdv F (red M fuel A T E)) := by
  apply optorama_small w N lam hN hNw hsmall
  · intro T; split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · norm_num
  · intro T
    dsimp only
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have h2 : 2 * (N : ℝ) ≤ 2 ^ 1200 := two_mul_le_pow N 1199 hsmall
    have : (1 : ℝ) ≤ (Nat.clog 2 N : ℝ) + (Nat.clog 2 N : ℝ) ^ 2 / (Nat.log 2 lam : ℝ) ^ 2 +
        (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1 := by
      have := div_nonneg (sq_nonneg (Nat.clog 2 N : ℝ)) (sq_nonneg (Nat.log 2 lam : ℝ))
      have := pow_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Nat.log 2 lam))) 9
      have := Nat.cast_nonneg (α := ℝ) (Nat.clog 2 N)
      linarith
    generalize (2 : ℝ) ^ 1200 = B at *
    generalize ((Nat.clog 2 N : ℝ) + (Nat.clog 2 N : ℝ) ^ 2 / (Nat.log 2 lam : ℝ) ^ 2 +
        (Nat.log 2 (Nat.log 2 lam) : ℝ) ^ 9 + 1) = X at *
    clear hsmall hNw
    have hB : 0 ≤ B := by have := Nat.cast_nonneg (α := ℝ) N; linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hT, mul_le_mul_of_nonneg_left this (mul_nonneg hB hT)]
  · exact le_mul_pow N 1200 _

end OblivRAMLib.PartialORAM

end


-- ===== Solutions.PerfORAM.SecK =====
section

set_option autoImplicit false

/-! # PerfORAM.SecK — U6: `perfect_oram` from `CompactStmt` -/

namespace PerfORAM.RbE

open OblivRAM OblivRAMLib Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt Finset EmbedR

theorem D_le_clog (N : ℕ) (hN : 1 ≤ N) : Params.D N ≤ Nat.clog 2 N :=
  Nat.clog_mono_right 2 (by unfold Params.N0; omega)

theorem large (hC : CompactStmt) (w N : ℕ) (hN : 2 ^ 1099 < N) (hNw : N < 2 ^ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      CostBound N M fuel (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3)
        (2 ^ 1100 * (N + 1)) ∧
      StatSecure N M fuel (fun _ => 0) := by
  have A := pa_of w N hN hNw
  have P := A.ph hC
  refine ⟨M (w := w) hC (Params.D N) (Params.K N), PA.fuelOf w, cost_bound hC P _ ?_ _ ?_, secure hC P⟩
  · intro T
    set L := Nat.clog 2 N
    have hDL : Params.D N ≤ L := D_le_clog N (by omega)
    have h1 := sum_L hC P T
    have h2 := sum_gC (Params.D N) (Params.K N)
    have h3 := arith (Params.D N) (Params.K N) L hDL (by have := A.hKD; omega)
    have h4 : T * ∑ j ∈ Finset.range (Params.K N), gC (Params.D N) (j + 1) ≤
        T * (Params.K N * gC (Params.D N) (Params.K N)) := Nat.mul_le_mul_left _ h2
    have h5 : T * (74 + Params.D N * (Params.K N * 145 + 72) + 4 * (Params.K N * gC (Params.D N) (Params.K N)))
        ≤ T * (2 ^ 1100 * (L + 1) ^ 3) := Nat.mul_le_mul_left _ h3
    have h6 : T * (74 + Params.D N * (Params.K N * 145 + 72) + 4 * (Params.K N * gC (Params.D N) (Params.K N)))
        = T * (74 + Params.D N * (Params.K N * 145 + 72)) + 4 * (T * (Params.K N * gC (Params.D N) (Params.K N))) := by
      ring
    have hn : ∑ i ∈ Finset.range T, Lf (w := w) hC (Params.D N) (Params.K N) ((nxF (Params.K N))^[i] (0, false))
        ≤ 2 ^ 1100 * T * (L + 1) ^ 3 := by
      have : T * (2 ^ 1100 * (L + 1) ^ 3) = 2 ^ 1100 * T * (L + 1) ^ 3 := by ring
      omega
    have := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at this ⊢
    exact this
  · have hX : Params.D N * 2 ^ Params.K N ≤ N / 4 + 64 := by have := A.hX; have := A.hP; omega
    have h1 := memEnd_le (Params.D N) (Params.K N) _ hX
    set E : ℕ := 2 ^ 1008
    have e : (2 : ℕ) ^ 1100 = 2 ^ 92 * E := by rw [← pow_add]
    have q1 : E * (N / 4 + 64) ≤ 64 * (E * (N + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 64 E, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have q2 : 600 ≤ E * (N + 1) := by
      have : 600 ≤ E := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 10 ≤ 1008 by norm_num))
      exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    have q3 : 65 * (E * (N + 1)) ≤ 2 ^ 92 * (E * (N + 1)) :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 7 ≤ 92 by norm_num)))
    rw [e, Nat.mul_assoc]
    omega

/-- `OptORAM.perfect_oram`, given the statement of `OptCompact.tight_compaction`. -/
theorem perfect_oram_of (hC : CompactStmt) (w N : ℕ) (hN : 1 ≤ N) (hNw : N < 2 ^ w) :
    ∃ (M : Machine w 1021) (fuel : ℕ),
      CostBound N M fuel (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3)
        (2 ^ 1100 * (N + 1)) ∧
      StatSecure N M fuel (fun _ => 0) := by
  by_cases h : N ≤ 2 ^ 1099
  · exact OblivRAMLib.PartialORAM.perfect_oram_small w N hN hNw h
  · exact large hC w N (by omega) hNw

end PerfORAM.RbE

end


-- ===== Solutions.Headline.Restrict =====
section

set_option autoImplicit false

/-! # Headline.Restrict — register restriction and oracle independence

A machine is `U`-*local* (`Local U M`) if its step, on two register files that agree on `U`, gives
the same operation (same address, value, sample size, query) with next register files that again
agree on `U`. For an injective `e : Fin (K' + 3) → Fin (K + 3)` whose range is `U` and that fixes
the request registers `0,1,2` (`LowFix e`), the *restricted* machine `restr e M` on `K' + 3`
registers runs exactly like `M` seen through `e`: `run_restr`, `realRun_restr`. Hence `CostBound`
and `StatSecure` transfer verbatim (`costBound_restr`, `statSecure_restr`), and so does `NoQuery`
(the step never issues a random-oracle query); a `NoQuery` machine's runs do not depend on the
oracle (`run_noQuery`, `realRun_noQuery`). `e960` embeds `Fin 963` onto
`U960 = {i < 959} ∪ {i ≥ 1020}` of `Fin 1024`. -/

namespace Headline.Restrict

open OblivRAM OblivRAMLib

variable {w K K' : ℕ}

/-- `r` and `r'` agree on `U`. -/
def Agr (U : Fin (K + 3) → Prop) (r r' : Regs w K) : Prop := ∀ i, U i → r i = r' i

/-- Two operations agree up to `U`: same kind and data, next register files agree on `U`. -/
inductive OpAgr (U : Fin (K + 3) → Prop) : Op w K → Op w K → Prop
  | read (a : ℕ) (nx nx' : Word w → Regs w K) :
      (∀ v, Agr U (nx v) (nx' v)) → OpAgr U (.read a nx) (.read a nx')
  | write (a : ℕ) (v : Word w) (nx nx' : Regs w K) :
      Agr U nx nx' → OpAgr U (.write a v nx) (.write a v nx')
  | sample (m : ℕ) (hm : 0 < m) (nx nx' : Fin m → Regs w K) :
      (∀ i, Agr U (nx i) (nx' i)) → OpAgr U (.sample m hm nx) (.sample m hm nx')
  | query (x : Fin 3 → Word w) (nx nx' : Word w → Regs w K) :
      (∀ v, Agr U (nx v) (nx' v)) → OpAgr U (.query x nx) (.query x nx')
  | halt : OpAgr U .halt .halt

/-- The step only reads, and only carries over, the registers in `U`. -/
def Local (U : Fin (K + 3) → Prop) (M : Machine w K) : Prop :=
  ∀ r r', Agr U r r' → OpAgr U (M.step r) (M.step r')

/-- The step never queries the random oracle. -/
def NoQuery (M : Machine w K) : Prop :=
  ∀ (r : Regs w K) (x : Fin 3 → Word w) (nx : Word w → Regs w K), M.step r ≠ Op.query x nx

section agr
variable {U : Fin (K + 3) → Prop}

theorem Agr.refl (r : Regs w K) : Agr U r r := fun _ _ => rfl

theorem Agr.app {r r' : Regs w K} (h : Agr U r r') {i : Fin (K + 3)} (hi : U i) : r i = r' i := h i hi

theorem Agr.update {r r' : Regs w K} (h : Agr U r r') (i : Fin (K + 3)) {v v' : Word w}
    (hv : v = v') : Agr U (Function.update r i v) (Function.update r' i v') := by
  intro j hj
  by_cases e : j = i
  · subst e; simp [hv]
  · simp [Function.update_of_ne e, h j hj]

end agr

/-! ### The restricted machine -/

section restr
variable (e : Fin (K' + 3) → Fin (K + 3))

/-- Restrict every next register file along `e`. -/
def opMap : Op w K → Op w K'
  | .read a nx => .read a (fun v => nx v ∘ e)
  | .write a v nx => .write a v (nx ∘ e)
  | .sample m hm nx => .sample m hm (fun i => nx i ∘ e)
  | .query x nx => .query x (fun v => nx v ∘ e)
  | .halt => .halt

/-- Extend a small register file by zeros. -/
noncomputable def ext (s : Regs w K') : Regs w K := Function.extend e s (fun _ => Word.zero w)

def rangeP : Fin (K + 3) → Prop := fun i => ∃ j, e j = i

/-- The restricted machine on `K' + 3` registers. -/
noncomputable def restr (M : Machine w K) : Machine w K' := ⟨fun s => opMap e (M.step (ext e s))⟩

/-- `e` fixes the request registers and maps the others to non-request registers. -/
def LowFix : Prop := ∀ j : Fin (K' + 3), (j.val < 3 → (e j).val = j.val) ∧ (3 ≤ j.val → 3 ≤ (e j).val)

variable {e}

theorem ext_comp (he : Function.Injective e) (s : Regs w K') : ext e s ∘ e = s := by
  funext j; simp only [Function.comp, ext]; exact he.extend_apply s _ j

theorem agr_ext (he : Function.Injective e) (r : Regs w K) : Agr (rangeP e) r (ext e (r ∘ e)) := by
  rintro i ⟨j, rfl⟩
  simp [ext, he.extend_apply]

theorem comp_eq_of_agr {r r' : Regs w K} (h : Agr (rangeP e) r r') : r ∘ e = r' ∘ e := by
  funext j; exact h (e j) ⟨j, rfl⟩

theorem opMap_eq {o o' : Op w K} (h : OpAgr (rangeP e) o o') : opMap (w := w) e o = opMap e o' := by
  cases h with
  | read a nx nx' h => simp only [opMap]; congr 1; funext v; exact comp_eq_of_agr (h v)
  | write a v nx nx' h => simp only [opMap]; congr 1; exact comp_eq_of_agr h
  | sample m hm nx nx' h => simp only [opMap]; congr 1; funext i; exact comp_eq_of_agr (h i)
  | query x nx nx' h => simp only [opMap]; congr 1; funext v; exact comp_eq_of_agr (h v)
  | halt => rfl

variable {M : Machine w K}

theorem restr_step (he : Function.Injective e) (hL : Local (rangeP e) M) (r : Regs w K) :
    (restr e M).step (r ∘ e) = opMap e (M.step r) :=
  (opMap_eq (hL _ _ (agr_ext he r))).symm

/-- Restrict an outcome. -/
def resX (e : Fin (K' + 3) → Fin (K + 3)) :
    Option (Regs w K × Mem w × Trace) → Option (Regs w K' × Mem w × Trace) :=
  Option.map fun x => (x.1 ∘ e, x.2)

theorem run_restr (he : Function.Injective e) (hL : Local (rangeP e) M) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (mem : Mem w),
      (M.run O f r mem).map (resX e) = (restr e M).run O f (r ∘ e) mem := by
  intro f
  induction f with
  | zero => intro r mem; simp only [Machine.run, resX, PMF.pure_map]; rfl
  | succ f ih =>
    intro r mem
    have hs := restr_step he hL r
    cases h : M.step r with
    | halt =>
      rw [h] at hs
      rw [Machine.run_succ_halt M O f r mem h, Machine.run_succ_halt _ O f _ mem hs, resX, PMF.pure_map]
      rfl
    | read a nx =>
      rw [h] at hs
      rw [Machine.run_succ_read M O f r mem h, Machine.run_succ_read _ O f _ mem hs, ← ih,
        PMF.map_comp, PMF.map_comp]
      congr 1; funext x; cases x <;> rfl
    | write a v nx =>
      rw [h] at hs
      rw [Machine.run_succ_write M O f r mem h, Machine.run_succ_write _ O f _ mem hs, ← ih,
        PMF.map_comp, PMF.map_comp]
      congr 1; funext x; cases x <;> rfl
    | sample m hm nx =>
      rw [h] at hs
      rw [Machine.run_succ_sample M O f r mem h, Machine.run_succ_sample _ O f _ mem hs, PMF.map_bind]
      congr 1; funext i; exact ih _ _
    | query x nx =>
      rw [h] at hs
      rw [Machine.run_succ_query M O f r mem h, Machine.run_succ_query _ O f _ mem hs]
      exact ih _ _

theorem setIn_comp (hlow : LowFix e) (r : Regs w K) (x : Fin 3 → Word w) :
    setIn r x ∘ e = setIn (r ∘ e) x := by
  funext j
  simp only [Function.comp, setIn]
  by_cases hj : j.val < 3
  · have h1 := (hlow j).1 hj
    rw [dif_pos (by omega), dif_pos hj]
    congr 1; exact Fin.ext h1
  · have h1 := (hlow j).2 (by omega)
    rw [dif_neg (by omega), dif_neg hj]

theorem e_zero (hlow : LowFix e) : e 0 = 0 := Fin.ext ((hlow 0).1 (by simp))

theorem realRun_restr (he : Function.Injective e) (hL : Local (rangeP e) M) (hlow : LowFix e)
    {N : ℕ} (fuel : ℕ) (O : Oracle w) (A : Adversary w N) :
    ∀ (T : ℕ) (r : Regs w K) (mem : Mem w) (h : Hist w),
      realRun M fuel O A T r mem h = realRun (restr e M) fuel O A T (r ∘ e) mem h := by
  intro T
  induction T with
  | zero => intro r mem h; rfl
  | succ T ih =>
    intro r mem h
    rw [realRun_succ, realRun_succ, ← setIn_comp hlow, ← run_restr he hL, PMF.bind_map]
    congr 1; funext o
    rcases o with _ | ⟨r', mem', tr⟩
    · rfl
    · simp only [Function.comp, resX, Option.map_some]
      rw [ih]
      simp [e_zero hlow]

theorem realExp_restr (he : Function.Injective e) (hL : Local (rangeP e) M) (hlow : LowFix e)
    {N : ℕ} (fuel : ℕ) (A : Adversary w N) (T : ℕ) :
    realExp M fuel A T = realExp (restr e M) fuel A T := by
  unfold realExp
  congr 1; funext O
  rw [realRun_restr he hL hlow]; rfl

theorem costBound_restr (he : Function.Injective e) (hL : Local (rangeP e) M) (hlow : LowFix e)
    {N : ℕ} {fuel : ℕ} {C : ℕ → ℝ} {S : ℕ} (h : CostBound N M fuel C S) :
    CostBound N (restr e M) fuel C S := by
  intro O A T hh hm
  apply h O A T hh
  rw [realRun_restr he hL hlow]; exact hm

theorem statSecure_restr (he : Function.Injective e) (hL : Local (rangeP e) M) (hlow : LowFix e)
    {N : ℕ} {fuel : ℕ} {ε : ℕ → ℝ} (h : StatSecure N M fuel ε) :
    StatSecure N (restr e M) fuel ε := by
  obtain ⟨Sim, hS⟩ := h
  exact ⟨Sim, fun A T => by rw [← realExp_restr he hL hlow]; exact hS A T⟩

theorem noQuery_restr (h : NoQuery M) : NoQuery (restr e M) := by
  intro s x nx hq
  change opMap e (M.step (ext e s)) = _ at hq
  cases hs : M.step (ext e s) with
  | query x' nx' => exact h _ _ _ hs
  | _ => rw [hs] at hq; simp [opMap] at hq

end restr

/-! ### Oracle independence -/

theorem run_noQuery {M : Machine w K} (h : NoQuery M) (O O' : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (mem : Mem w), M.run O f r mem = M.run O' f r mem := by
  intro f
  induction f with
  | zero => intro r mem; rfl
  | succ f ih =>
    intro r mem
    cases hs : M.step r with
    | halt => rw [Machine.run_succ_halt M O f r mem hs, Machine.run_succ_halt M O' f r mem hs]
    | read a nx => rw [Machine.run_succ_read M O f r mem hs, Machine.run_succ_read M O' f r mem hs, ih]
    | write a v nx => rw [Machine.run_succ_write M O f r mem hs, Machine.run_succ_write M O' f r mem hs, ih]
    | sample m hm nx =>
      rw [Machine.run_succ_sample M O f r mem hs, Machine.run_succ_sample M O' f r mem hs]
      congr 1; funext i; exact ih _ _
    | query x nx => exact absurd hs (h r x nx)

theorem realRun_noQuery {M : Machine w K} (h : NoQuery M) {N : ℕ} (fuel : ℕ) (O O' : Oracle w)
    (A : Adversary w N) : ∀ (T : ℕ) (r : Regs w K) (mem : Mem w) (hh : Hist w),
      realRun M fuel O A T r mem hh = realRun M fuel O' A T r mem hh := by
  intro T
  induction T with
  | zero => intro r mem hh; rfl
  | succ T ih =>
    intro r mem hh
    rw [realRun_succ, realRun_succ, run_noQuery h O O']
    congr 1; funext o
    rcases o with _ | ⟨r', mem', tr⟩
    · rfl
    · exact ih _ _ _

/-! ### The embedding `Fin 963 ↪ Fin 1024` -/

/-- `U960`: registers `0..958` and `1020..1023`. -/
def U960 (i : Fin 1024) : Prop := i.val < 959 ∨ 1020 ≤ i.val

instance : DecidablePred U960 := fun i => by unfold U960; infer_instance

def e960 (j : Fin (960 + 3)) : Fin (1021 + 3) :=
  if h : j.val < 959 then ⟨j.val, by omega⟩ else ⟨j.val + 61, by omega⟩

theorem e960_inj : Function.Injective e960 := by
  intro a b hab
  have := congrArg Fin.val hab
  unfold e960 at this
  apply Fin.ext
  split_ifs at this <;> simp at this <;> omega

theorem e960_low : LowFix e960 := by
  intro j
  constructor
  · intro hj; unfold e960; rw [dif_pos (by omega)]
  · intro hj; unfold e960; split_ifs <;> simp; omega

theorem rangeP_e960 : rangeP e960 = U960 := by
  funext i
  apply propext
  unfold rangeP U960
  constructor
  · rintro ⟨j, rfl⟩; unfold e960; split_ifs <;> simp <;> omega
  · intro hi
    by_cases h : i.val < 959
    · exact ⟨⟨i.val, by omega⟩, by unfold e960; rw [dif_pos (by simpa using h)]⟩
    · refine ⟨⟨i.val - 61, by omega⟩, ?_⟩
      unfold e960; rw [dif_neg (by simp; omega)]; apply Fin.ext; simp; omega

/-- **Register restriction to 963 registers.** A `U960`-local, query-free machine on 1024 registers
gives a machine on 963 registers with the same real runs, hence the same cost bound and security. -/
theorem restrict960 {N : ℕ} (M : Machine w 1021) (fuel : ℕ) (C : ℕ → ℝ) (S : ℕ) (ε : ℕ → ℝ)
    (hL : Local U960 M) (hQ : NoQuery M) (hC : CostBound N M fuel C S) (hS : StatSecure N M fuel ε) :
    ∃ M' : Machine w 960, CostBound N M' fuel C S ∧ StatSecure N M' fuel ε ∧ NoQuery M' := by
  rw [← rangeP_e960] at hL
  exact ⟨restr e960 M, costBound_restr e960_inj hL e960_low hC,
    statSecure_restr e960_inj hL e960_low hS, noQuery_restr hQ⟩

end Headline.Restrict

end


-- ===== Solutions.Headline.Perf960 =====
section

set_option autoImplicit false

/-! # Headline.Perf960 — `perfect_oram` on 963 registers, without oracle queries (D2)

Both machines behind the accepted `OptORAM.perfect_oram` are `U960`-local and query-free:
* `PerfORAM.Mach.M` (`N > 2^1099`) uses registers `0..523` (request, controller `515..523`,
  EmbedR scratch `3..514`), the fetched block `600..671` and the gate counter/draw `1020..1023`
  (`mach_local`, `mach_noQuery`); the rebuild circuits have arity `≤ 512` (`rbc_spec`);
* the linear-scan ORAM `ScanORAM.scanM` (`N ≤ 2^1099`) uses registers `0..6`.
`perfect_oram_960_of` restricts them along `e960` (`Restrict.restrict960`). -/

namespace Headline.Perf960

open OblivRAM OblivRAMLib Headline.Restrict

variable {w : ℕ}

abbrev Ag (r r' : Regs w 1021) : Prop := Agr U960 r r'

theorem u_lt {i : Fin 1024} (h : i.val < 959) : U960 i := Or.inl h

/-! ### Straight-line programs -/

section prog

open PerfORAM PerfORAM.Prog PerfORAM.Mach PerfORAM.Enc PerfORAM.Abs PerfORAM.Rebuild

/-- An instruction is `U960`-local. -/
def InsLoc : Ins w 1021 → Prop
  | .rd a u => ∀ r r' : Regs w 1021, Ag r r' → a r = a r' ∧ ∀ v, Ag (u r v) (u r' v)
  | .wr a v u => ∀ r r' : Regs w 1021, Ag r r' → a r = a r' ∧ v r = v r' ∧ Ag (u r) (u r')

theorem u_fR (i : ℕ) : U960 (fR i) := u_lt (by simp only [fR]; omega)

theorem strip_agr {r r' : Regs w 1021} (h : Ag r r') : Ag (strip Res r) (strip Res r') := by
  intro i hi; unfold strip; split_ifs
  · rfl
  · exact h i hi

theorem withRes_agr {x x' r r' : Regs w 1021} (hx : Ag x x') (h : Ag r r') (c : ℕ) :
    Ag (withRes Res pcR x r c) (withRes Res pcR x' r' c) := by
  intro i hi; unfold withRes; split_ifs
  · rfl
  · exact h i hi
  · exact hx i hi

theorem wrap_agr (ins : Ins w 1021) (hI : InsLoc ins) {r r' : Regs w 1021} (h : Ag r r') :
    OpAgr U960 (opOf (wrapI Res pcR ins) r) (opOf (wrapI Res pcR ins) r') := by
  have hs := strip_agr h
  have hpc : pcOf pcR r = pcOf pcR r' := by unfold pcOf; rw [h.app (by decide)]
  cases ins with
  | rd a u =>
    obtain ⟨ha, hu⟩ := hI _ _ hs
    simp only [wrapI, opOf]; rw [ha, hpc]
    exact OpAgr.read _ _ _ fun v => withRes_agr (hu v) h _
  | wr a v u =>
    obtain ⟨ha, hv, hu⟩ := hI _ _ hs
    simp only [wrapI, opOf]; rw [ha, hv, hpc]
    exact OpAgr.write _ _ _ _ (withRes_agr hu h _)

theorem addrOf_eq {r r' : Regs w 1021} (h : Ag r r') : addrOf r = addrOf r' := by
  unfold addrOf; rw [h.app (by decide)]

theorem fresh_agr (b : ℕ) {r r' : Regs w 1021} (h : Ag r r') : Ag (fresh b r) (fresh b r') := by
  intro i hi; unfold fresh; split_ifs <;> first | rfl | exact h i hi

theorem setPtr_agr (bit : ℕ) {r r' : Regs w 1021} (h : Ag r r') : Ag (setPtr bit r) (setPtr bit r') := by
  unfold setPtr
  exact Agr.update (Agr.update h _ (h.app (u_fR _))) _ (h.app (u_fR _))

theorem nextBlk_agr (D d : ℕ) {r r' : Regs w 1021} (h : Ag r r') : Ag (nextBlk D d r) (nextBlk D d r') := by
  unfold nextBlk; rw [addrOf_eq h]; exact fresh_agr _ (setPtr_agr _ h)

theorem endDepth_agr (D d : ℕ) {r r' : Regs w 1021} (h : Ag r r') :
    Ag (endDepth D d r) (endDepth D d r') := by
  unfold endDepth; split_ifs
  · rw [addrOf_eq h]; exact Agr.update h _ (h.app (u_fR _))
  · exact nextBlk_agr D d h

theorem rootP_loc (D : ℕ) : ∀ ins ∈ rootP (w := w) D, InsLoc ins := by
  intro ins hins
  simp only [rootP, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hins
  rcases hins with ⟨i, -, rfl⟩ | rfl | rfl
  · intro r r' h; exact ⟨rfl, fun v => Agr.update h _ rfl⟩
  · intro r r' h; exact ⟨rfl, rfl, h⟩
  · intro r r' h; exact ⟨rfl, rfl, nextBlk_agr D D h⟩

theorem probeP_loc (D K k c : ℕ) : ∀ ins ∈ probeP (w := w) D K k c, InsLoc ins := by
  intro ins hins
  simp only [probeP, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hins
  rcases hins with (rfl | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · intro r r' h
    refine ⟨rfl, fun v => Agr.update h _ ?_⟩
    rw [h.app (show U960 rA by decide), h.app (show U960 rS by decide)]
  · intro r r' h
    refine ⟨by dsimp only; rw [h.app (show U960 rP by decide)], fun v => ?_⟩
    dsimp only
    rw [h.app (show U960 rA by decide)]
    split_ifs
    · exact Agr.update h _ rfl
    · exact h
  · intro r r' h
    exact ⟨by dsimp only; rw [h.app (show U960 rP by decide)], rfl, h⟩

theorem unitP_loc (D d : ℕ) : ∀ ins ∈ unitP (w := w) D d, InsLoc ins := by
  intro ins hins
  simp only [unitP, List.mem_map, List.mem_range] at hins
  obtain ⟨i, -, rfl⟩ := hins
  intro r r' h
  refine ⟨rfl, ?_, ?_⟩
  · unfold valU; rw [addrOf_eq h, h.app (show U960 0 by decide), h.app (show U960 2 by decide),
      h.app (u_fR _)]
  · split_ifs
    · exact endDepth_agr D d h
    · exact h

theorem prog_loc (D K t : ℕ) (top : Bool) : ∀ ins ∈ prog (w := w) D K t top, InsLoc ins := by
  intro ins hins
  simp only [prog, List.mem_append, List.mem_flatMap] at hins
  rcases hins with h | ⟨jd, -, h | h⟩
  · exact rootP_loc D ins h
  · obtain ⟨k, -, h⟩ := h; exact probeP_loc D K k _ ins h
  · exact unitP_loc D _ ins h

end prog

/-! ### Embedded circuits -/

section embed

open PerfORAM PerfORAM.EmbedR

theorem vReg_U {j : ℕ} (hj : j < 512) : U960 (vReg j) := u_lt (by rw [vReg_val (by omega)]; omega)

theorem idx_eq {r r' : Regs w 1021} (h : Ag r r') : idx r = idx r' := by
  unfold idx; rw [h.app (show U960 iGh by decide), h.app (show U960 iG by decide)]

theorem setIdx_agr {r r' : Regs w 1021} (h : Ag r r') (n : ℕ) : Ag (setIdx r n) (setIdx r' n) := by
  unfold setIdx; exact Agr.update (Agr.update h _ rfl) _ rfl

theorem advance_agr {r r' : Regs w 1021} (h : Ag r r') : Ag (advance r) (advance r') := by
  intro i hi; unfold advance; rw [idx_eq h]; split_ifs
  · rfl
  · exact setIdx_agr h _ i hi

theorem gateAt_mem {c : Circ w} {i : ℕ} {g : G w} (hg : gateAt c i = some g) : g ∈ c :=
  List.mem_of_mem_drop (List.mem_of_mem_head? hg)

theorem OpAgr.read' {a a' : ℕ} {nx nx' : Word w → Regs w 1021} (ha : a = a')
    (h : ∀ v, Ag (nx v) (nx' v)) : OpAgr U960 (.read a nx) (.read a' nx') := by
  subst ha; exact OpAgr.read _ _ _ h

theorem OpAgr.write' {a a' : ℕ} {v v' : Word w} {nx nx' : Regs w 1021} (ha : a = a') (hv : v = v')
    (h : Ag nx nx') : OpAgr U960 (.write a v nx) (.write a' v' nx') := by
  subst ha hv; exact OpAgr.write _ _ _ _ h

theorem Agr.update' {r r' : Regs w 1021} (h : Ag r r') {i i' : Fin 1024} {v v' : Word w}
    (hi : i = i') (hv : v = v') : Ag (Function.update r i v) (Function.update r' i' v') := by
  subst hi; exact Agr.update h _ hv

theorem embed_agr (c : Circ w) (hc : OblivCircuit.Circuit.MaxArity c 512) {r r' : Regs w 1021}
    (h : Ag r r') : OpAgr U960 (embedStep c r) (embedStep c r') := by
  have eJv : (r iJ).val = (r' iJ).val := by rw [h.app (show U960 iJ by decide)]
  unfold embedStep
  rw [idx_eq h]
  cases hg : gateAt c (idx r') with
  | none => exact OpAgr.halt
  | some g =>
    have hk : g.k ≤ 512 := hc g (gateAt_mem hg)
    dsimp only
    by_cases h1 : (r iJ).val < g.k
    · rw [dif_pos h1, dif_pos (show (r' iJ).val < g.k by rwa [← eJv])]
      exact OpAgr.read' (congrArg g.addr (Fin.ext eJv)) fun v =>
        Agr.update' (Agr.update' h (by rw [eJv]) rfl) rfl (by rw [eJv])
    · rw [dif_neg h1, dif_neg (show ¬ (r' iJ).val < g.k by rwa [← eJv])]
      by_cases h2 : (r iJ).val = g.k
      · rw [dif_pos h2, dif_pos (show (r' iJ).val = g.k by rwa [← eJv])]
        exact OpAgr.sample _ _ _ _ fun ρ => Agr.update (Agr.update h _ rfl) _ rfl
      · rw [dif_neg h2, dif_neg (show ¬ (r' iJ).val = g.k by rwa [← eJv])]
        by_cases h3 : (r iJ).val < 2 * g.k + 1
        · rw [dif_pos h3, dif_pos (show (r' iJ).val < 2 * g.k + 1 by rwa [← eJv])]
          have hv : vals r g.k = vals r' g.k := by
            funext i; exact h.app (vReg_U (by omega))
          have hρ : rhoOf g r = rhoOf g r' := by
            unfold rhoOf; rw [h.app (show U960 iR by decide)]
          refine OpAgr.write' (congrArg g.addr (Fin.ext (by simp only [eJv]))) ?_
            (Agr.update' h rfl (by rw [eJv]))
          rw [hv, hρ]; congr 1; exact Fin.ext (by simp only [eJv])
        · rw [dif_neg h3, dif_neg (show ¬ (r' iJ).val < 2 * g.k + 1 by rwa [← eJv])]
          exact OpAgr.sample _ _ _ _ fun _ => advance_agr h

theorem embed_noQuery (c : Circ w) (r : Regs w 1021) (x : Fin 3 → Word w) (nx : Word w → Regs w 1021) :
    embedStep c r ≠ Op.query x nx := by
  unfold embedStep
  cases gateAt c (idx r) with
  | none => simp
  | some g => dsimp only; split_ifs <;> simp

end embed

/-! ### The PerfORAM machine -/

section mach

open PerfORAM PerfORAM.Prog PerfORAM.Mach PerfORAM.Enc PerfORAM.Abs PerfORAM.Rebuild

variable (hC : PerfORAM.CompactStmt) (D K : ℕ)

theorem rbc_arity (j : ℕ) : OblivCircuit.Circuit.MaxArity (rbc (w := w) hC D K j) 512 := by
  by_cases h : RbCond (w := w) D K j
  · exact (PerfORAM.Run.rbc_spec (D := D) (K := K) hC j h).1
  · unfold rbc; rw [dif_neg h]; intro g hg; simp at hg

theorem toRb_agr {r r' : Regs w 1021} (h : Ag r r') : Ag (toRb r) (toRb r') := by
  unfold toRb; exact Agr.update (Agr.update h _ rfl) _ rfl

theorem mach_local : Local U960 (Mach.M (w := w) hC D K) := by
  intro r r' h
  have e1 : r 1 = r' 1 := h.app (by decide)
  have eph : r phR = r' phR := h.app (by decide)
  have et : tOf r = tOf r' := by unfold tOf; rw [h.app (show U960 tR by decide)]
  have etop : topOf r = topOf r' := by unfold topOf; rw [h.app (show U960 topR by decide)]
  have epc : pcOf pcR r = pcOf pcR r' := by unfold pcOf; rw [h.app (show U960 pcR by decide)]
  have eidx : EmbedR.idx r = EmbedR.idx r' := idx_eq h
  have efin : fin K r = fin K r' := by
    unfold fin; rw [et, etop, h.app (show U960 rAns by decide)]
  show OpAgr U960 (step hC D K r) (step hC D K r')
  unfold step
  rw [e1, eph, et, etop, epc, eidx]
  split_ifs with c1 c2 c3 c4 c5
  · exact OpAgr.halt
  · exact wrap_agr _ (prog_loc D K _ _ _ (List.getElem_mem _)) h
  · exact OpAgr.sample _ _ _ _ fun _ => withRes_agr h (toRb_agr h) _
  · exact embed_agr _ (rbc_arity hC D K _) h
  · rw [efin]; exact OpAgr.sample _ _ _ _ fun _ => Agr.refl _
  · exact OpAgr.halt

theorem opOf_ne_query (ins : Ins w 1021) (r : Regs w 1021) (x : Fin 3 → Word w)
    (nx : Word w → Regs w 1021) : opOf ins r ≠ Op.query x nx := by
  cases ins <;> simp [opOf]

theorem mach_noQuery : NoQuery (Mach.M (w := w) hC D K) := by
  intro r x nx hq
  change step hC D K r = _ at hq
  unfold step at hq
  split_ifs at hq <;> first
    | exact opOf_ne_query _ r x nx hq
    | exact embed_noQuery _ r x nx hq

end mach

/-! ### The linear-scan machine -/

section scan

open ScanORAM

theorem scan_local (N : ℕ) : Local U960 (scanM w N) := by
  intro r r' h
  have e1 : r 1 = r' 1 := h.app (by decide)
  have eP : r iP = r' iP := h.app (by decide)
  have eI : r iI = r' iI := h.app (by decide)
  show OpAgr U960 ((scanM w N).step r) ((scanM w N).step r')
  simp only [scanM]
  rw [e1, eP, eI]
  split_ifs
  · exact OpAgr.halt
  · exact OpAgr.read _ _ _ fun v => by
      unfold afterRead; exact Agr.update (Agr.update h _ rfl) _ rfl
  · exact OpAgr.sample _ _ _ _ fun _ => by
      unfold finalize
      exact Agr.update (Agr.update (Agr.update (Agr.update h _ (h.app (by decide))) _ rfl) _ rfl) _ rfl
  · have ev : newVal r = newVal r' := by
      unfold newVal
      rw [eI, h.app (show U960 1 by decide), h.app (show U960 0 by decide), h.app (show U960 2 by decide),
        h.app (show U960 iV by decide)]
    rw [ev]
    refine OpAgr.write _ _ _ _ ?_
    unfold afterWrite
    refine Agr.update (Agr.update (Agr.update h _ ?_) _ (by rw [eI])) _ rfl
    rw [eI, h.app (show U960 1 by decide), h.app (show U960 iV by decide), h.app (show U960 iA by decide)]

theorem scan_noQuery (N : ℕ) : NoQuery (scanM w N) := by
  intro r x nx hq
  change (if r 1 = marker w then _ else _) = _ at hq
  split_ifs at hq

end scan

/-! ### The two regimes with explicit machines (copies of `SecK.large` and `scan_oram`) -/

section explicit

open PerfORAM PerfORAM.RbE Abs Rebuild Enc Prog Mach Look OblivRAMLib.CExt Finset EmbedR

/-- `PerfORAM.RbE.large`, with the machine `Mach.M hC (D N) (K N)` named. -/
theorem large_M (hC : CompactStmt) (w N : ℕ) (hN : 2 ^ 1099 < N) (hNw : N < 2 ^ w) :
    CostBound N (Mach.M (w := w) hC (Params.D N) (Params.K N)) (PA.fuelOf w)
        (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3) (2 ^ 1100 * (N + 1)) ∧
      StatSecure N (Mach.M (w := w) hC (Params.D N) (Params.K N)) (PA.fuelOf w) (fun _ => 0) := by
  have A := pa_of w N hN hNw
  have P := A.ph hC
  refine ⟨cost_bound hC P _ ?_ _ ?_, secure hC P⟩
  · intro T
    set L := Nat.clog 2 N
    have hDL : Params.D N ≤ L := D_le_clog N (by omega)
    have h1 := sum_L hC P T
    have h2 := sum_gC (Params.D N) (Params.K N)
    have h3 := arith (Params.D N) (Params.K N) L hDL (by have := A.hKD; omega)
    have h4 : T * ∑ j ∈ Finset.range (Params.K N), gC (Params.D N) (j + 1) ≤
        T * (Params.K N * gC (Params.D N) (Params.K N)) := Nat.mul_le_mul_left _ h2
    have h5 : T * (74 + Params.D N * (Params.K N * 145 + 72) + 4 * (Params.K N * gC (Params.D N) (Params.K N)))
        ≤ T * (2 ^ 1100 * (L + 1) ^ 3) := Nat.mul_le_mul_left _ h3
    have h6 : T * (74 + Params.D N * (Params.K N * 145 + 72) + 4 * (Params.K N * gC (Params.D N) (Params.K N)))
        = T * (74 + Params.D N * (Params.K N * 145 + 72)) + 4 * (T * (Params.K N * gC (Params.D N) (Params.K N))) := by
      ring
    have hn : ∑ i ∈ Finset.range T, Lf (w := w) hC (Params.D N) (Params.K N) ((nxF (Params.K N))^[i] (0, false))
        ≤ 2 ^ 1100 * T * (L + 1) ^ 3 := by
      have : T * (2 ^ 1100 * (L + 1) ^ 3) = 2 ^ 1100 * T * (L + 1) ^ 3 := by ring
      omega
    have := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at this ⊢
    exact this
  · have hX : Params.D N * 2 ^ Params.K N ≤ N / 4 + 64 := by have := A.hX; have := A.hP; omega
    have h1 := memEnd_le (Params.D N) (Params.K N) _ hX
    set E : ℕ := 2 ^ 1008
    have e : (2 : ℕ) ^ 1100 = 2 ^ 92 * E := by rw [← pow_add]
    have q1 : E * (N / 4 + 64) ≤ 64 * (E * (N + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 64 E, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have q2 : 600 ≤ E * (N + 1) := by
      have : 600 ≤ E := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 10 ≤ 1008 by norm_num))
      exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    have q3 : 65 * (E * (N + 1)) ≤ 2 ^ 92 * (E * (N + 1)) :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 7 ≤ 92 by norm_num)))
    rw [e, Nat.mul_assoc]
    omega

end explicit

section explicitScan

open ScanORAM

/-- `ScanORAM.scan_oram` (first two conjuncts), with the machine `scanM w N` named. -/
theorem scan_M (w N : ℕ) (hN1 : 1 ≤ N) (hN : N < 2 ^ w) :
    CostBound N (scanM w N) (2 * N + 2) (fun T => 2 * (N : ℝ) * T) N ∧
      StatSecure N (scanM w N) (2 * N + 2) (fun _ => 0) := by
  refine ⟨?_, ?_⟩
  · intro O A T h hh
    rw [realRun_init hN hN1, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hh
    subst hh
    have htr := idealRun_traces A (fun _ => scanTrace N) T (fun _ => Word.zero w) []
    refine ⟨?_, ?_⟩
    · have hmap : ((idealRun A (fun _ => scanTrace N) T (fun _ => Word.zero w) []).map
          fun x => (x.2.length : ℝ)) = List.replicate T (2 * (N : ℝ)) := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp [idealRun_length], ?_⟩
        intro b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        rcases htr x hx with hx | ⟨i, hi⟩
        · simp at hx
        · rw [hi, scanTrace_length]; push_cast; ring
      show _ ≤ 2 * (N : ℝ) * T
      rw [hmap, List.sum_replicate, nsmul_eq_mul]; ring_nf; rfl
    · intro x hx e he
      rcases htr x hx with hx | ⟨i, hi⟩
      · simp at hx
      · rw [hi] at he; exact mem_scanTrace he
  · refine ⟨fun T => PMF.pure (List.replicate T (scanTrace N)), fun A T => ?_⟩
    apply close_of_eq _ le_rfl
    simp only [realExp, realRun_init hN hN1, PMF.bind_const, idealExp, PMF.pure_map]
    congr 2
    apply idealRun_congr
    intro i _ hi
    simp at hi
    simp [List.getD_eq_getElem?_getD, hi]

end explicitScan

/-! ### D2: `perfect_oram_960` -/

/-- **`OptORAM.perfect_oram_960`** (draft intermediate), given the statement of
`OptCompact.tight_compaction`: the accepted `perfect_oram` on `963` registers, plus: the machine
never queries the random oracle. -/
theorem perfect_oram_960_of (hC : PerfORAM.CompactStmt) (w N : ℕ) (hN : 1 ≤ N) (hNw : N < 2 ^ w) :
    ∃ (M : Machine w 960) (fuel : ℕ),
      CostBound N M fuel (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3)
        (2 ^ 1100 * (N + 1)) ∧
      StatSecure N M fuel (fun _ => 0) ∧
      ∀ (r : Regs w 960) (x : Fin 3 → Word w) (nx : Word w → Regs w 960), M.step r ≠ Op.query x nx := by
  by_cases h : N ≤ 2 ^ 1099
  · obtain ⟨hc, hs⟩ := scan_M w N hN hNw
    have hc' : CostBound N (ScanORAM.scanM w N) (2 * N + 2)
        (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3) (2 ^ 1100 * (N + 1)) := by
      refine costBound_mono hc (fun T => ?_) (PartialORAM.le_mul_pow N 1100 1)
      have h1 : (1 : ℝ) ≤ ((Nat.clog 2 N : ℝ) + 1) ^ 3 :=
        one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (Nat.clog 2 N); linarith)
      have h2 : 2 * (N : ℝ) ≤ 2 ^ 1100 := PartialORAM.two_mul_le_pow N 1099 h
      have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      generalize (2 : ℝ) ^ 1100 = B at *
      generalize ((Nat.clog 2 N : ℝ) + 1) ^ 3 = X at *
      clear h hNw hc hs
      have hB : 0 ≤ B := by have := Nat.cast_nonneg (α := ℝ) N; linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 hT, mul_le_mul_of_nonneg_left h1 (mul_nonneg hB hT)]
    obtain ⟨M', h1, h2, h3⟩ := restrict960 _ _ _ _ _ (scan_local N) (scan_noQuery N) hc' hs
    exact ⟨M', _, h1, h2, h3⟩
  · obtain ⟨hc, hs⟩ := large_M hC w N (by omega) hNw
    obtain ⟨M', h1, h2, h3⟩ := restrict960 _ _ _ _ _ (mach_local hC _ _) (mach_noQuery hC _ _) hc hs
    exact ⟨M', _, h1, h2, h3⟩

end Headline.Perf960


end


open OblivRAM

theorem solution (w N : ℕ) (hN : 1 ≤ N) (hNw : N < 2 ^ w) :
    ∃ (M : Machine w 960) (fuel : ℕ),
      CostBound N M fuel (fun T => 2 ^ 1100 * (T : ℝ) * ((Nat.clog 2 N : ℝ) + 1) ^ 3)
        (2 ^ 1100 * (N + 1)) ∧
      StatSecure N M fuel (fun _ => 0) ∧
      ∀ (r : Regs w 960) (x : Fin 3 → Word w) (nx : Word w → Regs w 960),
        M.step r ≠ Op.query x nx :=
  Headline.Perf960.perfect_oram_960_of OptCompact.tight_compaction w N hN hNw
