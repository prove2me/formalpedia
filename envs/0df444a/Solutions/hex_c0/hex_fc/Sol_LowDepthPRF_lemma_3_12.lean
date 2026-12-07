-- Prove2me | solution 1 for LowDepthPRF.lemma_3_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:07:47.801389+00:00
-- url     : https://prove2.me/submissions/4ffb65ba-ffd3-4bfd-a79d-3172169cbff0

import Mathlib
import Definitions.hex_d8.hex_2a.Def_LowDepthPRF_Pseudorandom

namespace LowDepthPRF

namespace L312

variable {oa ob' : ℕ}

/-- Translate one instruction to an oracle with `ob` answer bits, reading wires through `f`. -/
def trInstr (ob : ℕ) (f : ℕ → ℕ) : Instr oa ob' → Instr oa ob
  | .const v => .const v
  | .not i => .not (f i)
  | .and i j => .and (f i) (f j)
  | .or i j => .or (f i) (f j)
  | .oracle args => .oracle (fun a => f (args a))

/-- Extend the wire map by the wires appended after `k` (old) / `k'` (new). -/
def extMap (f : ℕ → ℕ) (k k' : ℕ) : ℕ → ℕ := fun i => if i < k then f i else k' + (i - k)

def trGates (ob : ℕ) (f : ℕ → ℕ) (k k' : ℕ) : List (Instr oa ob') → List (Instr oa ob)
  | [] => []
  | g :: gs => trInstr ob f g ::
      trGates ob (extMap f k k') (k + g.width) (k' + (trInstr ob f g).width) gs

def finalMap (ob : ℕ) (f : ℕ → ℕ) (k k' : ℕ) : List (Instr oa ob') → ℕ → ℕ
  | [] => f
  | g :: gs => finalMap ob (extMap f k k') (k + g.width) (k' + (trInstr ob f g).width) gs

lemma trGates_length (ob : ℕ) (f : ℕ → ℕ) (k k' : ℕ) (gs : List (Instr oa ob')) :
    (trGates ob f k k' gs).length = gs.length := by
  induction gs generalizing f k k' with
  | nil => rfl
  | cons g gs ih => simp [trGates, ih]

lemma trGates_countP (ob : ℕ) (f : ℕ → ℕ) (k k' : ℕ) (gs : List (Instr oa ob')) :
    (trGates ob f k k' gs).countP Instr.isOracle = gs.countP Instr.isOracle := by
  induction gs generalizing f k k' with
  | nil => rfl
  | cons g gs ih =>
    have : (trInstr ob f g).isOracle = g.isOracle := by cases g <;> rfl
    simp [trGates, List.countP_cons, ih, this]

lemma step_spec {ob : ℕ} (hb : ob' ≤ ob) (O' : (Fin oa → Bool) → (Fin ob → Bool))
    (f : ℕ → ℕ) (k k' : ℕ) (w w' : List Bool) (hw : w.length = k) (hw' : w'.length = k')
    (hf : ∀ i < k, f i < k') (hval : ∀ i < k, w'.getD (f i) false = w.getD i false)
    (g : Instr oa ob') (hg : g.ReadsBelow k) :
    (Instr.step (fun y j => O' y (Fin.castLE hb j)) w g).length = k + g.width ∧
    (Instr.step O' w' (trInstr ob f g)).length = k' + (trInstr ob f g).width ∧
    (trInstr ob f g).ReadsBelow k' ∧
    (∀ i < k + g.width, extMap f k k' i < k' + (trInstr ob f g).width) ∧
    (∀ i < k + g.width, (Instr.step O' w' (trInstr ob f g)).getD (extMap f k k' i) false =
      (Instr.step (fun y j => O' y (Fin.castLE hb j)) w g).getD i false) := by
  have hlow : ∀ i < k, (extMap f k k' i) = f i := fun i hi => by simp [extMap, hi]
  have hhigh : ∀ i, k ≤ i → extMap f k k' i = k' + (i - k) := fun i hi => by
    simp [extMap, Nat.not_lt.mpr hi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases g <;> simp [Instr.step, Instr.width, hw]
  · cases g <;> simp [Instr.step, Instr.width, trInstr, hw']
  · cases g <;> simp_all [trInstr, Instr.ReadsBelow]
  · intro i hi
    by_cases hik : i < k
    · rw [hlow i hik]; have := hf i hik; omega
    · rw [hhigh i (by omega)]
      cases g <;> simp_all [trInstr, Instr.width] <;> omega
  · intro i hi
    by_cases hik : i < k
    · rw [hlow i hik]
      have h1 := hf i hik
      cases g <;> simp only [Instr.step, trInstr] <;>
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)] <;>
        exact hval i hik
    · rw [hhigh i (by omega)]
      obtain ⟨r, rfl⟩ : ∃ r, i = k + r := ⟨i - k, by omega⟩
      have hr : k + r - k = r := by omega
      rw [hr]
      cases g with
      | oracle args =>
        simp only [Instr.width] at hi
        have hargs : (fun a => w'.getD (f (args a)) false) = (fun a => w.getD (args a) false) :=
          funext fun a => hval _ (hg a)
        simp only [Instr.step, trInstr]
        rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
        simp only [hw, hw', Nat.add_sub_cancel_left, hargs]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
        simp [Fin.castLE]
      | _ =>
        simp only [Instr.width] at hi
        obtain rfl : r = 0 := by omega
        simp only [Instr.step, trInstr]
        rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
        simp [hw, hw']
        all_goals first | exact hval _ hg | (have h1 := hval _ hg.1; have h2 := hval _ hg.2; simp only [List.getD_eq_getElem?_getD] at h1 h2; rw [h1, h2])


lemma gates_spec {ob : ℕ} (hb : ob' ≤ ob) (O' : (Fin oa → Bool) → (Fin ob → Bool))
    (gs : List (Instr oa ob')) : ∀ (f : ℕ → ℕ) (k k' : ℕ) (w w' : List Bool),
    w.length = k → w'.length = k' → (∀ i < k, f i < k') →
    (∀ i < k, w'.getD (f i) false = w.getD i false) → Circuit.GatesWF k gs →
    Circuit.GatesWF k' (trGates ob f k k' gs) ∧
    (∀ i < Circuit.wireCount k gs, finalMap ob f k k' gs i <
        Circuit.wireCount k' (trGates ob f k k' gs) ∧
      ((trGates ob f k k' gs).foldl (Instr.step O') w').getD (finalMap ob f k k' gs i) false =
        (gs.foldl (Instr.step (fun y j => O' y (Fin.castLE hb j))) w).getD i false) := by
  induction gs with
  | nil =>
    intro f k k' w w' _ _ hf hval _
    exact ⟨trivial, fun i hi => ⟨hf i hi, hval i hi⟩⟩
  | cons g gs ih =>
    intro f k k' w w' hw hw' hf hval hwf
    obtain ⟨h1, h2, h3, h4, h5⟩ := step_spec hb O' f k k' w w' hw hw' hf hval g hwf.1
    obtain ⟨ih1, ih2⟩ := ih _ _ _ _ _ h1 h2 h4 h5 hwf.2
    exact ⟨⟨h3, ih1⟩, ih2⟩

/-- Initial wire map from the input embedding `π`. -/
def inMap {n n' : ℕ} (π : Fin n → Fin n') : ℕ → ℕ := fun i => if h : i < n then π ⟨i, h⟩ else 0

/-- The simulating circuit: reads its inputs through `π` and its oracle's first `ob'` bits. -/
def simC {n n' ob : ℕ} (π : Fin n → Fin n') (A : Circuit oa ob' n 1) : Circuit oa ob n' 1 where
  gates := trGates ob (inMap π) n n' A.gates
  out := fun j => finalMap ob (inMap π) n n' A.gates (A.out j)

lemma simC_spec {n n' ob : ℕ} (hb : ob' ≤ ob) (π : Fin n → Fin n') (A : Circuit oa ob' n 1)
    (hA : A.WF) :
    (simC (ob := ob) π A).WF ∧ (simC (ob := ob) π A).size = A.size ∧
    (simC (ob := ob) π A).queries = A.queries ∧
    ∀ O' x', (simC π A).eval O' x' = A.eval (fun y j => O' y (Fin.castLE hb j)) (x' ∘ π) := by
  have hf : ∀ i < n, inMap π i < n' := fun i hi => by simp [inMap, hi]
  have hval : ∀ (x' : Fin n' → Bool), ∀ i < n,
      (List.ofFn x').getD (inMap π i) false = (List.ofFn (x' ∘ π)).getD i false := by
    intro x' i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hf i hi), List.getD_eq_getElem _ _ (by simpa)]
    simp [inMap, hi]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (gates_spec hb (fun _ _ => false) A.gates _ n n' (List.ofFn (fun _ => false))
      (List.ofFn (fun _ => false)) (by simp) (by simp) hf (fun i hi => hval _ i hi) hA.1).1
  · intro j
    exact ((gates_spec hb (fun _ _ => false) A.gates _ n n' (List.ofFn (fun _ => false))
      (List.ofFn (fun _ => false)) (by simp) (by simp) hf (fun i hi => hval _ i hi)
      hA.1).2 _ (hA.2 j)).1
  · exact trGates_length _ _ _ _ _
  · exact trGates_countP _ _ _ _ _
  · intro O' x'
    funext j
    exact ((gates_spec hb O' A.gates _ n n' (List.ofFn (x' ∘ π)) (List.ofFn x') (by simp)
      (by simp) hf (hval x') hA.1).2 _ (hA.2 j)).2

/-- Split `b` bits into the first `b'` and the remaining `b - b'`. -/
def splitEquiv {b' b : ℕ} (hb : b' ≤ b) :
    (Fin b → Bool) ≃ (Fin b' → Bool) × (Fin (b - b') → Bool) where
  toFun v := (fun j => v (Fin.castLE hb j), fun j => v ⟨b' + j, by omega⟩)
  invFun p := fun i => if h : (i : ℕ) < b' then p.1 ⟨i, h⟩ else p.2 ⟨i - b', by omega⟩
  left_inv v := by
    funext i
    by_cases h : (i : ℕ) < b'
    · simp [h, Fin.castLE]
    · simp only [h, dite_false]; congr 1; ext; simp; omega
  right_inv p := by
    ext j
    · simp [Fin.castLE]
    · simp

lemma uprob_equiv {Ω Ω₂ : Type} [Fintype Ω] [Fintype Ω₂] (e : Ω ≃ Ω₂) (P : Ω₂ → Prop) :
    uprob (fun ω => P (e ω)) = uprob P := by
  classical
  unfold uprob
  rw [Fintype.card_congr e]
  congr 2
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact_mod_cast Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

lemma uprob_fst {Ω E : Type} [Fintype Ω] [Fintype E] [Nonempty E] (P : Ω → Prop) :
    uprob (fun p : Ω × E => P p.1) = uprob P := by
  classical
  unfold uprob
  have : (Finset.univ.filter (fun p : Ω × E => P p.1)) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset E) := by
    ext p; simp
  rw [this, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have hE : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [mul_div_mul_right _ _ hE.ne']

lemma uprob_proj {Ω Ω' E : Type} [Fintype Ω] [Fintype Ω'] [Fintype E] [Nonempty E]
    (e : Ω ≃ Ω' × E) (g : Ω → Ω') (hg : ∀ ω, (e ω).1 = g ω) (P : Ω' → Prop) :
    uprob (fun ω => P (g ω)) = uprob P := by
  rw [← uprob_fst (E := E) P, ← uprob_equiv e]
  simp only [hg]

/-- Input embedding for the weak game: inputs kept, each output block's first `b'` bits. -/
def weakπ (q a : ℕ) {b' b : ℕ} (hb : b' ≤ b) : Fin (q * a + q * b') → Fin (q * a + q * b) :=
  Fin.addCases (fun i => Fin.castAdd (q * b) i)
    (fun i => Fin.natAdd (q * a)
      (finProdFinEquiv ((finProdFinEquiv.symm i).1, Fin.castLE hb (finProdFinEquiv.symm i).2)))

lemma weakSample_restrict {q a b' b : ℕ} (hb : b' ≤ b) (x : Fin q → Fin a → Bool)
    (y : Fin q → Fin b → Bool) :
    weakSample x (fun i j => y i (Fin.castLE hb j)) = weakSample x y ∘ weakπ q a hb := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [weakSample, weakπ]
  · simp [weakSample, weakπ, flatten]

end L312

end LowDepthPRF

open LowDepthPRF LowDepthPRF.L312 in
theorem solution {K : Type} [Fintype K] [Nonempty K] (ty : PRType) {a b : ℕ} (F : FunFam K a b)
    (q : ℕ) (t ε : ℝ) (b' : ℕ) (hb : b' ≤ b) (hF : TypePR ty F q t ε) :
    TypePR ty (restrictFam F b' hb) q t ε := by
  cases ty with
  | strong =>
    intro A hWF hsize hq
    obtain ⟨h1, h2, h3, h4⟩ := simC_spec (ob := b) hb (id : Fin 0 → Fin 0) A hWF
    have key := hF (simC id A) h1 (by rw [h2]; exact hsize) (by rw [h3]; exact hq)
    have e0 : ∀ x' : Fin 0 → Bool, x' ∘ id = fun i => i.elim0 := fun x' => funext fun i => i.elim0
    have hreal : (strongReal F).prOne (simC id A) = (strongReal (restrictFam F b' hb)).prOne A := by
      simp only [Game.prOne, strongReal, h4, e0]; rfl
    have hideal : (strongIdeal a b).prOne (simC id A) = (strongIdeal a b').prOne A := by
      simp only [Game.prOne, strongIdeal, h4, e0]
      exact uprob_proj (P := fun R : (Fin a → Bool) → Fin b' → Bool => A.eval R _ 0 = true)
        ((Equiv.piCongrRight fun _ => splitEquiv hb).trans (Equiv.arrowProdEquivProdArrow _ _ _))
        _ (fun _ => rfl)
    unfold adv at key ⊢
    rwa [← hreal, ← hideal]
  | weak =>
    intro A hWF hsize hq
    obtain ⟨h1, h2, h3, h4⟩ := simC_spec (ob := 0) le_rfl (weakπ q a hb) A hWF
    have key := hF (simC (weakπ q a hb) A) h1 (by rw [h2]; exact hsize) (by rw [h3]; exact hq)
    have eO : (fun (y : Fin 0 → Bool) (j : Fin 0) =>
        (fun (_ : Fin 0 → Bool) (i : Fin 0) => i.elim0 : (Fin 0 → Bool) → Fin 0 → Bool) y
          (Fin.castLE le_rfl j)) = fun _ i => i.elim0 := funext fun _ => funext fun i => i.elim0
    have hreal : (weakReal F q).prOne (simC (weakπ q a hb) A) =
        (weakReal (restrictFam F b' hb) q).prOne A := by
      simp only [Game.prOne, weakReal, h4, eO, ← weakSample_restrict]; rfl
    have hideal : (weakIdeal a b q).prOne (simC (weakπ q a hb) A) =
        (weakIdeal a b' q).prOne A := by
      simp only [Game.prOne, weakIdeal, h4, eO, ← weakSample_restrict]
      exact uprob_proj
        (P := fun ω : (Fin q → Fin a → Bool) × (Fin q → Fin b' → Bool) =>
          A.eval (fun _ i => i.elim0) (weakSample ω.1 ω.2) 0 = true)
        ((Equiv.prodCongr (Equiv.refl _)
          ((Equiv.piCongrRight fun _ => splitEquiv hb).trans
            (Equiv.arrowProdEquivProdArrow _ _ _))).trans (Equiv.prodAssoc _ _ _).symm)
        (fun ω => (ω.1, fun i j => ω.2 i (Fin.castLE hb j))) (fun _ => rfl)
    unfold adv at key ⊢
    rwa [← hreal, ← hideal]
