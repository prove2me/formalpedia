-- Prove2me | solution 1 for ParityBarrier563.Trilinear.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:58:03.736183+00:00
-- url     : https://prove2.me/submissions/24046a71-6851-4757-b8fa-4fe20548058e

import Mathlib
import Definitions.hex_2d.hex_73.Def_ParityBarrier563_Trilinear_Correlation
import Definitions.hex_e7.hex_21.Def_ParityBarrier563_Trilinear_Restriction
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ParityBarrier563.Trilinear
namespace L3Aux

section Rep
variable {W : Type} [Fintype W] [DecidableEq W]

def RepLE (b : ℕ) (F : RealFn W) (c : ℝ) : Prop :=
  ∃ (N : ℕ) (a : Fin N → ℝ) (J : Fin N → BoolFn W),
    (∀ j, IsCNF b (J j)) ∧ (∀ x, F x = ∑ j, a j * ind (J j) x) ∧ ∑ j, |a j| ≤ c

lemma sizeB_nonneg (b : ℕ) (F : RealFn W) : 0 ≤ sizeB b F := by
  unfold sizeB
  apply Real.sInf_nonneg
  rintro r ⟨N, a, J, -, -, rfl⟩
  exact Finset.sum_nonneg (fun j _ => abs_nonneg _)

lemma RepLE.sizeB_le {b : ℕ} {F : RealFn W} {c : ℝ} (h : RepLE b F c) : sizeB b F ≤ c := by
  obtain ⟨N, a, J, hJ, hF, hc⟩ := h
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨N, a, J, hJ, hF, rfl⟩) hc
  rintro r ⟨N, a, J, -, -, rfl⟩
  exact Finset.sum_nonneg (fun j _ => abs_nonneg _)

lemma RepLE.congr {b : ℕ} {F G : RealFn W} {c : ℝ} (h : RepLE b F c) (hFG : ∀ x, F x = G x) :
    RepLE b G c := by
  obtain ⟨N, a, J, hJ, hF, hc⟩ := h
  exact ⟨N, a, J, hJ, fun x => by rw [← hFG x, hF x], hc⟩

lemma RepLE.mono {b : ℕ} {F : RealFn W} {c c' : ℝ} (h : RepLE b F c) (hc : c ≤ c') :
    RepLE b F c' := by
  obtain ⟨N, a, J, hJ, hF, hc0⟩ := h
  exact ⟨N, a, J, hJ, hF, hc0.trans hc⟩

lemma rep_zero (b : ℕ) : RepLE b (fun _ : W → Bool => (0:ℝ)) 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun x => by simp, by simp⟩

lemma isCNF_true (b : ℕ) : IsCNF b (fun _ : W → Bool => true) :=
  ⟨∅, le_top, by simp, by simp⟩

lemma rep_one (b : ℕ) : RepLE b (fun _ : W → Bool => (1:ℝ)) 1 :=
  ⟨1, fun _ => 1, fun _ _ => true, fun _ => isCNF_true b, fun x => by simp [ind], by simp⟩

lemma isCNF_and {b : ℕ} {J K : BoolFn W} (hJ : IsCNF b J) (hK : IsCNF b K) :
    IsCNF b (fun x => J x && K x) := by
  obtain ⟨F, -, hFw, hF⟩ := hJ
  obtain ⟨G, -, hGw, hG⟩ := hK
  refine ⟨F ∪ G, le_top, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_union.1 hC with h | h
    exacts [hFw C h, hGw C h]
  · intro x
    rw [Bool.and_eq_true, hF x, hG x]
    constructor
    · rintro ⟨h1, h2⟩ C hC
      rcases Finset.mem_union.1 hC with h | h
      exacts [h1 C h, h2 C h]
    · intro h
      exact ⟨fun C hC => h C (Finset.mem_union_left _ hC),
        fun C hC => h C (Finset.mem_union_right _ hC)⟩

lemma ind_and (J K : BoolFn W) (x : W → Bool) :
    ind (fun x => J x && K x) x = ind J x * ind K x := by
  unfold ind; rcases h1 : J x <;> rcases h2 : K x <;> simp [h1, h2]

lemma RepLE.mul {b : ℕ} {F : RealFn W} {c : ℝ} {K : BoolFn W} (h : RepLE b F c) (hK : IsCNF b K) :
    RepLE b (fun x => F x * ind K x) c := by
  obtain ⟨N, a, J, hJ, hF, hc⟩ := h
  refine ⟨N, a, fun j x => J j x && K x, fun j => isCNF_and (hJ j) hK, fun x => ?_, hc⟩
  dsimp only
  rw [hF x, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ind_and]; ring

lemma RepLE.sub {b : ℕ} {F G : RealFn W} {c₁ c₂ : ℝ} (hF : RepLE b F c₁) (hG : RepLE b G c₂) :
    RepLE b (fun x => F x - G x) (c₁ + c₂) := by
  obtain ⟨N₁, a₁, J₁, hJ₁, hF₁, hc₁⟩ := hF
  obtain ⟨N₂, a₂, J₂, hJ₂, hF₂, hc₂⟩ := hG
  refine ⟨N₁ + N₂, Fin.append a₁ (fun j => - a₂ j), Fin.append J₁ J₂, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using hJ₁ i
    · simpa [Fin.append_right] using hJ₂ i
  · intro x
    dsimp only
    rw [Fin.sum_univ_add, hF₁ x, hF₂ x]
    simp only [Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib]
    ring
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, abs_neg]
    linarith

lemma isCNF_pullback {W' : Type} [Fintype W'] [DecidableEq W'] {b : ℕ} (ι : W' → W)
    {J : BoolFn W'} (hJ : IsCNF b J) : IsCNF b (fun z : W → Bool => J (fun v => z (ι v))) := by
  obtain ⟨F, -, hFw, hF⟩ := hJ
  refine ⟨F.image (fun C => C.image (fun l => (ι l.1, l.2))), le_top, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hC'
    refine le_trans ?_ (hFw C hC)
    unfold width
    rw [Finset.image_image]
    have : (Prod.fst ∘ (fun l : W' × Bool => (ι l.1, l.2))) = ι ∘ Prod.fst := rfl
    rw [this, ← Finset.image_image]
    exact Finset.card_image_le
  · intro z
    rw [hF]
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ClauseSat]
    constructor
    · intro h C hC
      obtain ⟨l, hl, hl'⟩ := h C hC
      exact ⟨_, ⟨l, hl, rfl⟩, hl'⟩
    · intro h C hC
      obtain ⟨_, ⟨l, hl, rfl⟩, hl'⟩ := h C hC
      exact ⟨l, hl, hl'⟩

lemma RepLE.pullback {W' : Type} [Fintype W'] [DecidableEq W'] {b : ℕ} (ι : W' → W)
    {G : RealFn W'} {c : ℝ} (h : RepLE b G c) :
    RepLE b (fun z : W → Bool => G (fun v => z (ι v))) c := by
  obtain ⟨N, a, J, hJ, hF, hc⟩ := h
  exact ⟨N, a, fun j z => J j (fun v => z (ι v)), fun j => isCNF_pullback ι (hJ j),
    fun x => hF _, hc⟩

end Rep


section Clauses
variable {V : Type} [Fintype V] [DecidableEq V]

lemma fill_some {ρ : Restriction V} {z : Live ρ → Bool} {v : V} {c : Bool} (h : ρ v = some c) :
    fill ρ z v = c := by
  unfold fill; split <;> simp_all

lemma fill_none {ρ : Restriction V} {z : Live ρ → Bool} {v : V} (h : ρ v = none) :
    fill ρ z v = z ⟨v, h⟩ := by
  unfold fill; split <;> simp_all

def vars (C : LitSet V) : Finset V := C.image Prod.fst
def liveVars (C : LitSet V) (ρ : Restriction V) : Finset V := (vars C).filter (fun v => ρ v = none)
def SatR (C : LitSet V) (ρ : Restriction V) : Prop := ∃ l ∈ C, ρ l.1 = some l.2
def FalsR (C : LitSet V) (ρ : Restriction V) : Prop := ∀ l ∈ C, ρ l.1 = some (!l.2)
def WideR (b : ℕ) (C : LitSet V) (ρ : Restriction V) : Prop := ¬ SatR C ρ ∧ b < (liveVars C ρ).card
def NonTaut (C : LitSet V) : Prop := ∀ v, ¬ ((v, true) ∈ C ∧ (v, false) ∈ C)
def rC (C : LitSet V) (ρ : Restriction V) : Restriction V := fun v =>
  if ρ v = none ∧ (v, true) ∈ C then some false
  else if ρ v = none ∧ (v, false) ∈ C then some true else ρ v
def unfix (σ : Restriction V) (S : Finset V) : Restriction V := fun v => if v ∈ S then none else σ v

open Classical in
noncomputable def cost (b : ℕ) : List (LitSet V) → Restriction V → ℝ
  | [], _ => 1
  | C :: L, ρ => if FalsR C ρ then 0 else
      cost b L ρ + if WideR b C ρ then cost b L (rC C ρ) else 0

noncomputable def HL (L : List (LitSet V)) : BoolFn V := by
  classical exact fun x => decide (∀ C ∈ L, ClauseSat C x)

omit [Fintype V] in
lemma ind_restrict (ρ : Restriction V) (F : BoolFn V) (z : Live ρ → Bool) :
    ind (restrict ρ F) z = ind F (fill ρ z) := rfl

open Classical in
lemma HL_cons (C : LitSet V) (L : List (LitSet V)) (x : V → Bool) :
    ind (HL (C :: L)) x = (if ClauseSat C x then 1 else 0) * ind (HL L) x := by
  classical
  unfold ind HL
  by_cases h1 : ClauseSat C x <;> by_cases h2 : ∀ C ∈ L, ClauseSat C x <;> simp_all

lemma rC_none {C : LitSet V} {ρ : Restriction V} {v : V} (h : rC C ρ v = none) : ρ v = none := by
  unfold rC at h; split_ifs at h with h1 h2 <;> simp_all

lemma wide_not_fals {b : ℕ} {C : LitSet V} {ρ : Restriction V} (h : WideR b C ρ) : ¬ FalsR C ρ := by
  intro hf
  have : liveVars C ρ = ∅ := by
    unfold liveVars vars
    rw [Finset.filter_eq_empty_iff]
    intro v hv
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv
    simp [hf l hl]
  have h2 := h.2
  rw [this] at h2; simp at h2

theorem repA (b : ℕ) (hb : 1 ≤ b) (L : List (LitSet V)) :
    ∀ ρ : Restriction V, RepLE b (ind (restrict ρ (HL L))) (cost b L ρ) := by
  induction L with
  | nil =>
    intro ρ
    refine (rep_one b).congr (fun x => ?_)
    classical
    simp [ind, restrict, HL]
  | cons C L ih =>
    intro ρ
    classical
    by_cases hF : FalsR C ρ
    · have : cost b (C :: L) ρ = 0 := by simp [cost, hF]
      rw [this]
      refine (rep_zero b).congr (fun z => ?_)
      simp only [ind_restrict, HL_cons]
      have : ¬ ClauseSat C (fill ρ z) := by
        rintro ⟨l, hl, hl'⟩
        rw [fill_some (hF l hl)] at hl'
        cases l.2 <;> simp at hl'
      simp [this]
    have hc : cost b (C :: L) ρ = cost b L ρ + if WideR b C ρ then cost b L (rC C ρ) else 0 := by
      simp [cost, hF]
    rw [hc]
    by_cases hS : SatR C ρ
    · have hW : ¬ WideR b C ρ := fun h => h.1 hS
      rw [if_neg hW, add_zero]
      refine (ih ρ).congr (fun z => ?_)
      simp only [ind_restrict, HL_cons]
      have : ClauseSat C (fill ρ z) := by
        obtain ⟨l, hl, hl'⟩ := hS
        exact ⟨l, hl, by rw [fill_some hl']⟩
      simp [this]
    let K : LitSet (Live ρ) := Finset.univ.filter (fun l : Live ρ × Bool => (l.1.1, l.2) ∈ C)
    have hK : ∀ z, ClauseSat C (fill ρ z) ↔ ClauseSat K z := by
      intro z
      constructor
      · rintro ⟨l, hl, hl'⟩
        cases hρ : ρ l.1 with
        | some c =>
          rw [fill_some hρ] at hl'
          exact absurd ⟨l, hl, by rw [hρ, hl']⟩ hS
        | none =>
          refine ⟨(⟨l.1, hρ⟩, l.2), by simp [K, hl], ?_⟩
          rw [fill_none hρ] at hl'
          exact hl'
      · rintro ⟨l, hl, hl'⟩
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact ⟨(l.1.1, l.2), hl, by rw [fill_none l.1.2]; exact hl'⟩
    have hKw : width K ≤ (liveVars C ρ).card := by
      unfold width
      calc (K.image Prod.fst).card = ((K.image Prod.fst).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (liveVars C ρ).card := by
          apply Finset.card_le_card
          intro v hv
          simp only [Finset.mem_image, K, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          obtain ⟨u, ⟨l, hl, rfl⟩, rfl⟩ := hv
          simp only [liveVars, vars, Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨_, hl, rfl⟩, l.1.2⟩
    by_cases hW : WideR b C ρ
    · rw [if_pos hW]
      let vC : BoolFn (Live ρ) := fun z => decide (∀ l ∈ K, z l.1 = !l.2)
      have hvC : IsCNF b vC := by
        refine ⟨K.image (fun l => ({(l.1, !l.2)} : LitSet (Live ρ))), le_top, ?_, ?_⟩
        · intro D hD
          obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hD
          simp [width]; exact hb
        · intro z
          simp only [vC, decide_eq_true_eq, Finset.mem_image, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂, ClauseSat, Finset.mem_singleton, exists_eq_left]
      let ι : Live (rC C ρ) → Live ρ := fun v => ⟨v.1, rC_none v.2⟩
      have key := (ih ρ).sub (((ih (rC C ρ)).pullback ι).mul hvC)
      refine key.congr (fun z => ?_)
      simp only [ind_restrict, HL_cons, hK]
      by_cases hz : ClauseSat K z
      · have : ind vC z = 0 := by
          simp only [ind, vC]
          rw [if_neg]
          intro h
          rw [decide_eq_true_eq] at h
          obtain ⟨l, hl, hl'⟩ := hz
          rw [h l hl] at hl'
          cases l.2 <;> simp at hl'
        rw [this]; simp [hz]
      · have hv : ∀ l ∈ K, z l.1 = !l.2 := by
          intro l hl
          by_contra hne
          apply hz
          refine ⟨l, hl, ?_⟩
          cases h1 : z l.1 <;> cases h2 : l.2 <;> simp_all
        have h1 : ind vC z = 1 := by
          simp only [ind, vC]
          rw [if_pos (decide_eq_true hv)]
        have hfill : fill (rC C ρ) (fun v => z (ι v)) = fill ρ z := by
          funext v
          cases hρ : ρ v with
          | some c =>
            have : rC C ρ v = some c := by simp [rC, hρ]
            rw [fill_some this, fill_some hρ]
          | none =>
            by_cases ht : (v, true) ∈ C
            · have : rC C ρ v = some false := by simp [rC, hρ, ht]
              rw [fill_some this, fill_none hρ]
              have := hv (⟨v, hρ⟩, true) (by simp [K, ht])
              simpa using this.symm
            · by_cases hf : (v, false) ∈ C
              · have : rC C ρ v = some true := by simp [rC, hρ, ht, hf]
                rw [fill_some this, fill_none hρ]
                have := hv (⟨v, hρ⟩, false) (by simp [K, hf])
                simpa using this.symm
              · have hn : rC C ρ v = none := by simp [rC, hρ, ht, hf]
                rw [fill_none hn, fill_none hρ]
        rw [h1, hfill]; simp [hz]
    · rw [if_neg hW, add_zero]
      have hKb : width K ≤ b := by
        refine hKw.trans ?_
        by_contra h
        exact hW ⟨hS, by omega⟩
      have hKc : IsCNF b (clauseFn K) := ⟨{K}, le_top, by simpa using hKb, by
        intro x; simp [clauseFn]⟩
      refine ((ih ρ).mul hKc).congr (fun z => ?_)
      simp only [ind_restrict, HL_cons, hK]
      by_cases hz : ClauseSat K z <;> simp [ind, clauseFn, hz]

end Clauses

section Measure
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def wt (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

lemma weight_eq (p : ℝ) (ρ : Restriction V) : restrictionWeight p ρ = ∏ v, wt p (ρ v) := by
  unfold restrictionWeight
  refine Finset.prod_congr rfl (fun v _ => ?_)
  cases ρ v <;> rfl

lemma weight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Restriction V) :
    0 ≤ restrictionWeight p ρ := by
  rw [weight_eq]
  refine Finset.prod_nonneg (fun v _ => ?_)
  cases ρ v <;> simp [wt] <;> linarith

lemma weight_sum (p : ℝ) : ∑ ρ : Restriction V, restrictionWeight p ρ = 1 := by
  simp only [weight_eq]
  rw [← Fintype.prod_sum (fun (_ : V) (o : Option Bool) => wt p o)]
  refine Finset.prod_eq_one (fun v _ => ?_)
  simp [Fintype.sum_option, wt]; ring

lemma weight_unfix {p : ℝ} (hp1 : p < 1) (σ : Restriction V) (S : Finset V)
    (hS : ∀ v ∈ S, σ v ≠ none) :
    restrictionWeight p (unfix σ S) = restrictionWeight p σ * (2 * p / (1 - p)) ^ S.card := by
  classical
  rw [weight_eq, weight_eq, ← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S]
  have h1 : ∏ v ∈ S, wt p (unfix σ S v) = p ^ S.card := by
    rw [Finset.prod_congr rfl (g := fun _ => p), Finset.prod_const]
    intro v hv; simp [unfix, hv, wt]
  have h2 : ∏ v ∈ S, wt p (σ v) = ((1 - p) / 2) ^ S.card := by
    rw [Finset.prod_congr rfl (g := fun _ => (1 - p) / 2), Finset.prod_const]
    intro v hv
    have := hS v hv
    cases h : σ v with
    | none => exact absurd h this
    | some c => rfl
  have h3 : ∏ v ∈ Sᶜ, wt p (unfix σ S v) = ∏ v ∈ Sᶜ, wt p (σ v) := by
    refine Finset.prod_congr rfl (fun v hv => ?_)
    rw [Finset.mem_compl] at hv
    simp [unfix, hv]
  rw [h1, h2, h3]
  have hp : (1 - p) ≠ 0 := by linarith
  have : ((1 - p) / 2) ^ S.card * (2 * p / (1 - p)) ^ S.card = p ^ S.card := by
    rw [← mul_pow]; congr 1; field_simp
  rw [← this]; ring

lemma inner_le {b k : ℕ} {r : ℝ} (hr : 0 ≤ r) (X : Finset V) (hX : X.card ≤ k) :
    ∑ T ∈ X.powerset, (if b < T.card then r ^ T.card else 0) ≤
      ∑ ℓ ∈ Finset.Icc (b + 1) k, (k.choose ℓ : ℝ) * r ^ ℓ := by
  rw [Finset.sum_powerset_apply_card (fun m => if b < m then r ^ m else 0)]
  have hf : ∀ m, 0 ≤ (if b < m then r ^ m else 0) := fun m => by
    split_ifs <;> [exact pow_nonneg hr m; exact le_refl 0]
  calc ∑ m ∈ Finset.range (X.card + 1), X.card.choose m • (if b < m then r ^ m else 0)
      ≤ ∑ m ∈ Finset.range (X.card + 1), k.choose m • (if b < m then r ^ m else 0) := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        simp only [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose m hX) (hf m)
    _ ≤ ∑ m ∈ Finset.range (k + 1), k.choose m • (if b < m then r ^ m else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => ?_)
        · intro m; simp; omega
        · exact nsmul_nonneg (hf m) _
    _ = ∑ ℓ ∈ Finset.Icc (b + 1) k, (k.choose ℓ : ℝ) * r ^ ℓ := by
        have : Finset.Icc (b + 1) k = (Finset.range (k + 1)).filter (fun m => b < m) := by
          ext m; simp; omega
        rw [this, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        split_ifs <;> simp

open Classical in
theorem cm (b k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (C : LitSet V) (hC : NonTaut C)
    (hwk : (vars C).card ≤ k) (f : Restriction V → ℝ) (hf : ∀ ρ, 0 ≤ f ρ) :
    ∑ ρ, restrictionWeight p ρ * (if WideR b C ρ then f (rC C ρ) else 0) ≤
      (∑ ℓ ∈ Finset.Icc (b + 1) k, (k.choose ℓ : ℝ) * (2 * p / (1 - p)) ^ ℓ) *
        ∑ ρ, restrictionWeight p ρ * (if FalsR C ρ then f ρ else 0) := by
  classical
  set r := 2 * p / (1 - p) with hr_def
  have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  set θ := ∑ ℓ ∈ Finset.Icc (b + 1) k, (k.choose ℓ : ℝ) * r ^ ℓ
  have hθ0 : 0 ≤ θ := Finset.sum_nonneg (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _))
  let P := (Finset.univ ×ˢ (vars C).powerset).filter
    (fun q : Restriction V × Finset V => FalsR C q.1 ∧ b < q.2.card)
  have hL : ∑ ρ, restrictionWeight p ρ * (if WideR b C ρ then f (rC C ρ) else 0) =
      ∑ q ∈ P, restrictionWeight p (unfix q.1 q.2) * f q.1 := by
    have hmi : ∀ ρ, restrictionWeight p ρ * (if WideR b C ρ then f (rC C ρ) else 0) =
        if WideR b C ρ then restrictionWeight p ρ * f (rC C ρ) else 0 := fun ρ => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun ρ _ => hmi ρ), ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij' (fun q => unfix q.1 q.2) (fun ρ => (rC C ρ, liveVars C ρ))
      ?_ ?_ ?_ ?_ ?_
    · -- unfix of a good pair is wide
      intro q hq
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powerset] at hq
      obtain ⟨hS, hFq, hb⟩ := hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlive : liveVars C (unfix q.1 q.2) = q.2 := by
        ext v
        rw [liveVars, Finset.mem_filter]
        simp only [unfix]
        constructor
        · rintro ⟨hv, hn⟩
          by_contra hvS
          rw [if_neg hvS] at hn
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv
          rw [hFq l hl] at hn; simp at hn
        · intro hv; exact ⟨hS hv, by simp [hv]⟩
      refine ⟨?_, by rw [hlive]; exact hb⟩
      rintro ⟨l, hl, hl'⟩
      simp only [unfix] at hl'
      split_ifs at hl' with h
      rw [hFq l hl] at hl'
      cases h2 : l.2 <;> simp_all
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_, hρ.2⟩
      intro l hl
      by_cases hn : ρ l.1 = none
      · cases h2 : l.2
        · have ht : (l.1, true) ∉ C := fun ht => hC l.1 ⟨ht, by rw [← h2]; exact hl⟩
          simp [rC, hn, ht, ← h2, hl]
        · simp [rC, hn, ← h2, hl]
      · have : rC C ρ l.1 = ρ l.1 := by simp [rC, hn]
        rw [this]
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hn
        rw [hc]
        have : c ≠ l.2 := fun h => hρ.1 ⟨l, hl, by rw [hc, h]⟩
        cases c <;> cases h2 : l.2 <;> simp_all
    · intro q hq
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powerset] at hq
      obtain ⟨hS, hFq, hb⟩ := hq
      have hlive : liveVars C (unfix q.1 q.2) = q.2 := by
        ext v
        rw [liveVars, Finset.mem_filter]
        simp only [unfix]
        constructor
        · rintro ⟨hv, hn⟩
          by_contra hvS
          rw [if_neg hvS] at hn
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv
          rw [hFq l hl] at hn; simp at hn
        · intro hv; exact ⟨hS hv, by simp [hv]⟩
      refine Prod.ext ?_ hlive
      funext v
      simp only
      by_cases hv : v ∈ q.2
      · obtain ⟨l, hl, hlv⟩ := Finset.mem_image.1 (hS hv)
        have hσ := hFq l hl
        rw [hlv] at hσ
        by_cases ht : (v, true) ∈ C
        · have : q.1 v = some false := by
            have := hFq (v, true) ht; simpa using this
          simp [rC, unfix, hv, ht, this]
        · have hfC : (v, false) ∈ C := by
            cases h2 : l.2
            · rw [← h2, ← hlv]; exact hl
            · exact absurd (by rw [← h2, ← hlv]; exact hl) ht
          have : q.1 v = some true := by
            have := hFq (v, false) hfC; simpa using this
          simp [rC, unfix, hv, ht, hfC, this]
      · have h1 : ¬ (unfix q.1 q.2 v = none ∧ (v, true) ∈ C) := by
          rintro ⟨hn, ht⟩
          simp only [unfix, if_neg hv] at hn
          rw [hFq _ ht] at hn; simp at hn
        have h2 : ¬ (unfix q.1 q.2 v = none ∧ (v, false) ∈ C) := by
          rintro ⟨hn, ht⟩
          simp only [unfix, if_neg hv] at hn
          rw [hFq _ ht] at hn; simp at hn
        have hh : rC C (unfix q.1 q.2) v = unfix q.1 q.2 v := by
          unfold rC; rw [if_neg h1, if_neg h2]
        rw [hh]; simp [unfix, hv]
    · intro ρ hρ
      funext v
      simp only [unfix]
      split_ifs with hv
      · simp only [liveVars, Finset.mem_filter] at hv; exact hv.2.symm
      · have h1 : ¬ (ρ v = none ∧ (v, true) ∈ C) := by
          rintro ⟨hn, ht⟩
          exact hv (by simp only [liveVars, vars, Finset.mem_filter, Finset.mem_image]; exact ⟨⟨_, ht, rfl⟩, hn⟩)
        have h2 : ¬ (ρ v = none ∧ (v, false) ∈ C) := by
          rintro ⟨hn, ht⟩
          exact hv (by simp only [liveVars, vars, Finset.mem_filter, Finset.mem_image]; exact ⟨⟨_, ht, rfl⟩, hn⟩)
        simp only [rC, if_neg h1, if_neg h2]
    · intro q hq
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_powerset] at hq
      obtain ⟨hS, hFq, hb⟩ := hq
      have : rC C (unfix q.1 q.2) = q.1 := by
        funext v
        by_cases hv : v ∈ q.2
        · obtain ⟨l, hl, hlv⟩ := Finset.mem_image.1 (hS hv)
          by_cases ht : (v, true) ∈ C
          · have : q.1 v = some false := by
              have := hFq (v, true) ht; simpa using this
            simp [rC, unfix, hv, ht, this]
          · have hfC : (v, false) ∈ C := by
              cases h2 : l.2
              · rw [← h2, ← hlv]; exact hl
              · exact absurd (by rw [← h2, ← hlv]; exact hl) ht
            have : q.1 v = some true := by
              have := hFq (v, false) hfC; simpa using this
            simp [rC, unfix, hv, ht, hfC, this]
        · have h1 : ¬ (unfix q.1 q.2 v = none ∧ (v, true) ∈ C) := by
            rintro ⟨hn, ht⟩
            simp only [unfix, if_neg hv] at hn
            rw [hFq _ ht] at hn; simp at hn
          have h2 : ¬ (unfix q.1 q.2 v = none ∧ (v, false) ∈ C) := by
            rintro ⟨hn, ht⟩
            simp only [unfix, if_neg hv] at hn
            rw [hFq _ ht] at hn; simp at hn
          have hh : rC C (unfix q.1 q.2) v = unfix q.1 q.2 v := by
            unfold rC; rw [if_neg h1, if_neg h2]
          rw [hh]; simp [unfix, hv]
      simp only [this]
  rw [hL]
  have hW : ∀ q ∈ P, restrictionWeight p (unfix q.1 q.2) * f q.1 =
      restrictionWeight p q.1 * r ^ q.2.card * f q.1 := by
    intro q hq
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_powerset] at hq
    obtain ⟨hS, hFq, hb⟩ := hq
    rw [weight_unfix hp1]
    intro v hv
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hS hv)
    rw [hFq l hl]; simp
  rw [Finset.sum_congr rfl hW, Finset.sum_filter, Finset.sum_product]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun σ _ => ?_)
  by_cases hσ : FalsR C σ
  · simp only [hσ, true_and, if_true]
    have hin := inner_le (b := b) hr (vars C) hwk
    have hwσ : 0 ≤ restrictionWeight p σ * f σ :=
      mul_nonneg (weight_nonneg hp0.le hp1.le σ) (hf σ)
    calc ∑ S ∈ (vars C).powerset, (if b < S.card then restrictionWeight p σ * r ^ S.card * f σ else 0)
        = (restrictionWeight p σ * f σ) *
            ∑ S ∈ (vars C).powerset, (if b < S.card then r ^ S.card else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          split_ifs <;> ring
      _ ≤ (restrictionWeight p σ * f σ) * θ := mul_le_mul_of_nonneg_left hin hwσ
      _ = θ * (restrictionWeight p σ * f σ) := by ring
  · simp [hσ]

lemma cost_nonneg (b : ℕ) : ∀ (L : List (LitSet V)) (ρ : Restriction V), 0 ≤ cost b L ρ
  | [], _ => by simp [cost]
  | C :: L, ρ => by
    classical
    simp only [cost]
    split_ifs
    · exact le_refl 0
    · exact add_nonneg (cost_nonneg b L ρ) (cost_nonneg b L _)
    · simpa using cost_nonneg b L ρ

open Classical in
theorem expect_cost (b k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hθ : ∑ ℓ ∈ Finset.Icc (b + 1) k, (k.choose ℓ : ℝ) * (2 * p / (1 - p)) ^ ℓ ≤ 1) :
    ∀ L : List (LitSet V), (∀ C ∈ L, NonTaut C ∧ (vars C).card ≤ k) →
      ∑ ρ, restrictionWeight p ρ * cost b L ρ ≤ 1 := by
  intro L
  induction L with
  | nil => intro _; simp [cost, weight_sum]
  | cons C L ih =>
    intro hL
    classical
    have hC := hL C (by simp)
    have ih' := ih (fun D hD => hL D (by simp [hD]))
    have hsplit : ∀ ρ, restrictionWeight p ρ * cost b (C :: L) ρ =
        restrictionWeight p ρ * (if FalsR C ρ then 0 else cost b L ρ) +
        restrictionWeight p ρ * (if WideR b C ρ then cost b L (rC C ρ) else 0) := by
      intro ρ
      rw [← mul_add]; congr 1
      simp only [cost]
      by_cases hF : FalsR C ρ
      · have : ¬ WideR b C ρ := fun h => wide_not_fals h hF
        simp [hF, this]
      · simp [hF]
    rw [Finset.sum_congr rfl (fun ρ _ => hsplit ρ), Finset.sum_add_distrib]
    have hcm := cm b k hp0 hp1 C hC.1 hC.2 (cost b L) (cost_nonneg b L)
    set θ := ∑ ℓ ∈ Finset.Icc (b + 1) k, (k.choose ℓ : ℝ) * (2 * p / (1 - p)) ^ ℓ
    have hX0 : 0 ≤ ∑ ρ, restrictionWeight p ρ * (if FalsR C ρ then cost b L ρ else 0) :=
      Finset.sum_nonneg (fun ρ _ => mul_nonneg (weight_nonneg hp0.le hp1.le ρ)
        (by split_ifs; exacts [cost_nonneg b L ρ, le_refl 0]))
    have htot : ∑ ρ, restrictionWeight p ρ * (if FalsR C ρ then 0 else cost b L ρ) +
        ∑ ρ, restrictionWeight p ρ * (if FalsR C ρ then cost b L ρ else 0) =
        ∑ ρ, restrictionWeight p ρ * cost b L ρ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      split_ifs <;> ring
    nlinarith [mul_le_mul_of_nonneg_right hθ hX0]

end Measure

end L3Aux
end ParityBarrier563.Trilinear

open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.L3Aux in
theorem solution (V : Type) [Fintype V] [DecidableEq V] (k b : ℕ) (p : ℝ) (H : BoolFn V)
    (hb : 1 ≤ b) (hH : IsCNF k H) (hp0 : 0 < p) (hp1 : p < 1)
    (hθ : ∑ ℓ ∈ Finset.Icc (b + 1) k, (k.choose ℓ : ℝ) * (2 * p / (1 - p)) ^ ℓ ≤ 1) :
    restrExpect p (fun ρ => sizeB b (ind (restrict ρ H))) ≤ 1 := by
  classical
  obtain ⟨F, -, hFw, hF⟩ := hH
  let L := (F.filter (fun C => NonTaut C)).toList
  have hHL : ∀ x, H x = HL L x := by
    intro x
    have h1 : H x = true ↔ HL L x = true := by
      rw [hF x]
      simp only [HL, decide_eq_true_eq, L, Finset.mem_toList, Finset.mem_filter]
      constructor
      · intro h C hC; exact h C hC.1
      · intro h C hC
        by_cases hn : NonTaut C
        · exact h C ⟨hC, hn⟩
        · simp only [NonTaut, not_forall, not_not] at hn
          obtain ⟨v, ht, hf⟩ := hn
          cases hx : x v
          · exact ⟨_, hf, hx⟩
          · exact ⟨_, ht, hx⟩
    cases h : H x <;> cases h' : HL L x <;> simp_all
  have hL : ∀ C ∈ L, NonTaut C ∧ (vars C).card ≤ k := by
    intro C hC
    simp only [L, Finset.mem_toList, Finset.mem_filter] at hC
    exact ⟨hC.2, hFw C hC.1⟩
  have hexp := expect_cost b k hp0 hp1 hθ L hL
  unfold restrExpect
  refine le_trans (Finset.sum_le_sum (fun ρ _ => ?_)) hexp
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp0.le hp1.le ρ)
  have hrep := repA b hb L ρ
  have : ind (restrict ρ H) = ind (restrict ρ (HL L)) := by
    funext z; rw [ind_restrict, ind_restrict, ind, ind, hHL]
  show sizeB b (ind (restrict ρ H)) ≤ cost b L ρ
  rw [this]
  exact hrep.sizeB_le
