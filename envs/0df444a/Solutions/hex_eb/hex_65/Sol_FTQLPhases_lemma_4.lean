-- Prove2me | solution 1 for FTQLPhases.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:34:54.048326+00:00
-- url     : https://prove2.me/submissions/9fe8a74d-f959-40d5-8006-08bb8d084f1f

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases
import Theorems.hex_11.hex_8a.Thm_ScalablePassiveQRAM_Device_trace_norm_toolkit

open Matrix
open FTQLPhases

namespace L4

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]

/-- The configuration equal to `c` on `A` and to `x` off `A`. -/
def merge (A : Finset V) (c : ↥A → ZMod d) (x : Cfg V d) : Cfg V d :=
  fun q => if h : q ∈ A then c ⟨q, h⟩ else x q

/-- Kraus operator `|0_A⟩⟨c_A| ⊗ I` of the reset of the qudits in `A`. -/
def resetK (A : Finset V) (c : ↥A → ZMod d) : Op V d :=
  fun x y => if (∀ q ∈ A, x q = 0) ∧ y = merge A c x then 1 else 0

lemma merge_restr (A : Finset V) (c : ↥A → ZMod d) (x : Cfg V d) :
    restr A (merge A c x) = c := by
  funext q
  simp [restr, merge, q.2]

lemma merge_restr_compl (A : Finset V) (c : ↥A → ZMod d) (x : Cfg V d) :
    restr Aᶜ (merge A c x) = restr Aᶜ x := by
  funext q
  have : (q : V) ∉ A := Finset.mem_compl.mp q.2
  simp [restr, merge, this]

/-- `y = merge A c x` iff `y` agrees with `x` off `A` and with `c` on `A`. -/
lemma eq_merge_iff (A : Finset V) (c : ↥A → ZMod d) (x y : Cfg V d) :
    y = merge A c x ↔ (∀ q : ↥A, y q = c q) ∧ ∀ q, q ∉ A → y q = x q := by
  constructor
  · rintro rfl
    exact ⟨fun q => by simp [merge, q.2], fun q hq => by simp [merge, hq]⟩
  · rintro ⟨h1, h2⟩
    funext q
    by_cases hq : q ∈ A
    · simp only [merge, hq, dite_true]; exact h1 ⟨q, hq⟩
    · simp only [merge, hq, dite_false]; exact h2 q hq

lemma resetK_complete (A : Finset V) :
    ∑ c : ↥A → ZMod d, (resetK A c)ᴴ * resetK A c = 1 := by
  ext y y'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, resetK, Matrix.one_apply]
  -- the only contributing `x` is `y` with `A` reset to `0`
  set z0 : Cfg V d := merge A (fun _ => 0) y with hz0
  have hx : ∀ (c : ↥A → ZMod d) (x : Cfg V d), x ≠ z0 →
      star (if (∀ q ∈ A, x q = 0) ∧ y = merge A c x then (1 : ℂ) else 0) *
        (if (∀ q ∈ A, x q = 0) ∧ y' = merge A c x then 1 else 0) = 0 := by
    intro c x hxz
    by_cases h : (∀ q ∈ A, x q = 0) ∧ y = merge A c x
    · exfalso; apply hxz
      rw [hz0]
      funext q
      by_cases hq : q ∈ A
      · simp only [merge, hq, dite_true]; exact h.1 q hq
      · simp only [merge, hq, dite_false]
        rw [h.2]; simp [merge, hq]
    · rw [if_neg h]; simp
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_eq_single z0 (fun x _ hx' => hx c x hx')
    (fun h => absurd (Finset.mem_univ _) h))]
  have hz0A : ∀ q ∈ A, z0 q = 0 := fun q hq => by simp [hz0, merge, hq]
  by_cases hyy : y = y'
  · subst hyy
    rw [if_pos rfl]
    rw [Finset.sum_eq_single (restr A y)]
    · have : y = merge A (restr A y) z0 := by
        rw [eq_merge_iff]
        refine ⟨fun q => rfl, fun q hq => ?_⟩
        simp [hz0, merge, hq]
      rw [if_pos ⟨hz0A, this⟩]
      simp
    · intro c _ hc
      have : ¬ (y = merge A c z0) := by
        intro h
        apply hc
        rw [h, merge_restr]
      simp [this]
    · simp
  · rw [if_neg hyy]
    refine Finset.sum_eq_zero (fun c _ => ?_)
    by_cases h1 : y = merge A c z0
    · have : ¬ (y' = merge A c z0) := fun h2 => hyy (h1.trans h2.symm)
      simp [this]
    · simp [h1]

lemma opSuppIn_resetK (A : Finset V) (c : ↥A → ZMod d) : OpSuppIn (resetK A c) A := by
  constructor
  · rintro x y ⟨q, hq, hxy⟩
    simp only [resetK]
    rw [if_neg]
    rintro ⟨-, h⟩
    rw [eq_merge_iff] at h
    exact hxy (h.2 q hq).symm
  · intro x y x' y' hagree hxy hxy'
    simp only [resetK]
    have e1 : (∀ q ∈ A, x q = 0) ↔ (∀ q ∈ A, x' q = 0) := by
      constructor
      · intro h q hq; rw [← (hagree q hq).1]; exact h q hq
      · intro h q hq; rw [(hagree q hq).1]; exact h q hq
    have e2 : y = merge A c x ↔ y' = merge A c x' := by
      rw [eq_merge_iff, eq_merge_iff]
      constructor
      · rintro ⟨h1, -⟩
        exact ⟨fun q => by rw [← (hagree q q.2).2]; exact h1 q, fun q hq => (hxy' q hq).symm⟩
      · rintro ⟨h1, -⟩
        exact ⟨fun q => by rw [(hagree q q.2).2]; exact h1 q, fun q hq => (hxy q hq).symm⟩
    by_cases h : (∀ q ∈ A, x q = 0) ∧ y = merge A c x
    · rw [if_pos h, if_pos ⟨e1.mp h.1, e2.mp h.2⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨e1.mpr h'.1, e2.mpr h'.2⟩)]


/-- Entries of `Σ_c K_c X K_c†`: the partial trace over `A`, tensored with `|0_A⟩⟨0_A|`. -/
lemma reset_entry (A : Finset V) (X : Op V d) (x y : Cfg V d) :
    (∑ c : ↥A → ZMod d, resetK A c * X * (resetK A c)ᴴ) x y =
      if (∀ q ∈ A, x q = 0) ∧ (∀ q ∈ A, y q = 0) then
        ∑ c : ↥A → ZMod d, X (merge A c x) (merge A c y) else 0 := by
  rw [Matrix.sum_apply]
  have hterm : ∀ c : ↥A → ZMod d, (resetK A c * X * (resetK A c)ᴴ) x y =
      if (∀ q ∈ A, x q = 0) ∧ (∀ q ∈ A, y q = 0) then X (merge A c x) (merge A c y) else 0 := by
    intro c
    simp only [Matrix.mul_apply, conjTranspose_apply]
    have h1 : ∀ w, ∑ z, resetK A c x z * X z w =
        if (∀ q ∈ A, x q = 0) then X (merge A c x) w else 0 := by
      intro w
      rw [Finset.sum_eq_single (merge A c x)]
      · simp only [resetK, and_true]
        split_ifs <;> simp
      · intro z _ hz
        simp only [resetK]
        rw [if_neg (fun h => hz h.2)]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    have h2 : ∀ w, w ≠ merge A c y → resetK A c y w = 0 := by
      intro w hw
      simp only [resetK]
      rw [if_neg (fun h => hw h.2)]
    rw [Finset.sum_eq_single (merge A c y)]
    · have h3 : resetK A c y (merge A c y) = if (∀ q ∈ A, y q = 0) then 1 else 0 := by
        simp only [resetK, and_true]
      rw [h3]
      by_cases hx : ∀ q ∈ A, x q = 0 <;> by_cases hy : ∀ q ∈ A, y q = 0
      · simp only [eq_true hx, eq_true hy, and_self, if_true]; simp
      · simp only [eq_true hx, eq_false hy, and_false, if_false, if_true]; simp
      · simp only [eq_false hx, eq_true hy, false_and, if_false, if_true]; simp
      · simp only [eq_false hx, eq_false hy, and_false, if_false]; simp
    · intro w _ hw
      rw [h2 w hw]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  split_ifs <;> simp

/-- The reset forgets the `A`-factor of a product operator, up to its trace. -/
lemma reset_tensorSplit (A : Finset V) (ρA : Matrix (↥A → ZMod d) (↥A → ZMod d) ℂ)
    (σB : Matrix (↥(Aᶜ) → ZMod d) (↥(Aᶜ) → ZMod d) ℂ) (x y : Cfg V d) :
    (∑ c : ↥A → ZMod d, resetK A c * tensorSplit A ρA σB * (resetK A c)ᴴ) x y =
      if (∀ q ∈ A, x q = 0) ∧ (∀ q ∈ A, y q = 0) then
        ρA.trace * σB (restr Aᶜ x) (restr Aᶜ y) else 0 := by
  rw [reset_entry]
  split_ifs
  · simp only [tensorSplit, Matrix.of_apply, merge_restr, merge_restr_compl]
    rw [Matrix.trace, Finset.sum_mul]
    rfl
  · rfl

/-- The noise decomposition: identity with probability `1 − p`, reset of `A` with probability `p`.
Both terms use Kraus families indexed by `Option (A → ℤ_d)`, padded with zeros. -/
noncomputable abbrev noiseDec (A : Finset V) (p : ℝ) : KDecomp V d where
  ι := Bool
  pr := fun b => if b then p else 1 - p
  κ := fun _ => Option (↥A → ZMod d)
  K := fun b o => match b, o with
    | false, none => 1
    | false, some _ => 0
    | true, none => 0
    | true, some c => resetK A c

lemma noiseDec_complete (A : Finset V) (p : ℝ) (b : Bool) :
    ∑ o, ((noiseDec (d := d) A p).K b o)ᴴ * (noiseDec A p).K b o = 1 := by
  show ∑ o : Option (↥A → ZMod d), ((noiseDec (d := d) A p).K b o)ᴴ * (noiseDec A p).K b o = 1
  rw [Fintype.sum_option]
  cases b
  · simp [noiseDec]
  · simp only [noiseDec, conjTranspose_zero, Matrix.zero_mul, zero_add]
    exact resetK_complete A

lemma noiseDec_valid (A : Finset V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (noiseDec (d := d) A p).IsValid := by
  refine ⟨fun b => ?_, ?_, fun b => noiseDec_complete A p b⟩
  · show 0 ≤ (if b then p else 1 - p)
    cases b <;> simp <;> linarith
  · show ∑ b : Bool, (if b then p else 1 - p) = 1
    rw [Fintype.sum_bool]
    simp

lemma noiseDec_chan_false (A : Finset V) (p : ℝ) (X : Op V d) :
    (noiseDec (d := d) A p).chan false X = X := by
  show ∑ o : Option (↥A → ZMod d), (noiseDec (d := d) A p).K false o * X *
    ((noiseDec (d := d) A p).K false o)ᴴ = X
  rw [Fintype.sum_option]
  simp [noiseDec]

lemma noiseDec_chan_true (A : Finset V) (p : ℝ) (X : Op V d) :
    (noiseDec (d := d) A p).chan true X =
      ∑ c : ↥A → ZMod d, resetK A c * X * (resetK A c)ᴴ := by
  show ∑ o : Option (↥A → ZMod d), (noiseDec (d := d) A p).K true o * X *
    ((noiseDec (d := d) A p).K true o)ᴴ = _
  rw [Fintype.sum_option]
  simp [noiseDec]

lemma noiseDec_apply (A : Finset V) (p : ℝ) (X : Op V d) :
    (noiseDec (d := d) A p).apply X =
      ((1 - p : ℝ) : ℂ) • X + ((p : ℝ) : ℂ) • ∑ c : ↥A → ZMod d, resetK A c * X * (resetK A c)ᴴ := by
  show ∑ b : Bool, (((if b then p else 1 - p : ℝ)) : ℂ) • (noiseDec (d := d) A p).chan b X = _
  rw [Fintype.sum_bool, noiseDec_chan_false, noiseDec_chan_true]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [add_comm]

lemma opSuppIn_one_empty : OpSuppIn (1 : Op V d) ∅ := by
  constructor
  · rintro x y ⟨q, -, hq⟩
    rw [Matrix.one_apply_ne]
    intro h; exact hq (h ▸ rfl)
  · intro x y x' y' _ hxy hxy'
    have e1 : x = y := funext fun q => hxy q (Finset.notMem_empty q)
    have e2 : x' = y' := funext fun q => hxy' q (Finset.notMem_empty q)
    rw [e1, e2, Matrix.one_apply_eq, Matrix.one_apply_eq]

lemma opSuppIn_zero (A : Finset V) : OpSuppIn (0 : Op V d) A :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-- The Kraus channel of the term `b` of `noiseDec`. -/
noncomputable def termCh (A : Finset V) (p : ℝ) (b : Bool) : WildeQIT.QChannel (Cfg V d) (Cfg V d) where
  ι := Option (↥A → ZMod d)
  K := (noiseDec (d := d) A p).K b
  complete := noiseDec_complete A p b

lemma chanSupp_false (A : Finset V) (p : ℝ) :
    chanSupp ((noiseDec (d := d) A p).chan false) = ∅ := by
  have hsupp : ChannelSuppIn ((noiseDec (d := d) A p).chan false) ∅ := by
    refine ⟨termCh A p false, fun X => rfl, fun o => ?_⟩
    cases o with
    | none => exact opSuppIn_one_empty
    | some c => exact opSuppIn_zero ∅
  ext q
  simp only [Finset.notMem_empty, iff_false]
  intro hq
  unfold chanSupp at hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact Finset.notMem_empty q (hq ∅ hsupp)

lemma chanSupp_true (A : Finset V) (p : ℝ) :
    chanSupp ((noiseDec (d := d) A p).chan true) ⊆ A := by
  have hsupp : ChannelSuppIn ((noiseDec (d := d) A p).chan true) A := by
    refine ⟨termCh A p true, fun X => rfl, fun o => ?_⟩
    cases o with
    | none => exact opSuppIn_zero A
    | some c => exact opSuppIn_resetK A c
  intro q hq
  unfold chanSupp at hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact hq A hsupp

lemma noise_mem_locStoch (A : Finset V) (p lam : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 0 < lam)
    (hpB : ∀ B : Finset V, B ⊆ A → p ≤ lam ^ B.card) :
    (noiseDec (d := d) A p).apply ∈ LocStoch (V := V) (d := d) lam := by
  refine ⟨noiseDec A p, ⟨noiseDec_valid A p hp0 hp1, fun X => rfl⟩, fun B => ?_⟩
  show ∑ b : Bool, (if B ⊆ chanSupp ((noiseDec (d := d) A p).chan b) then
    (if b then p else 1 - p) else 0) ≤ lam ^ B.card
  rw [Fintype.sum_bool, chanSupp_false]
  simp only [if_true, Bool.false_eq_true, if_false]
  rcases B.eq_empty_or_nonempty with hB | hB
  · subst hB
    simp only [Finset.empty_subset, if_true, Finset.card_empty, pow_zero]
    linarith
  · have hne : ¬ B ⊆ ∅ := fun h => by
      obtain ⟨q, hq⟩ := hB
      exact Finset.notMem_empty q (h hq)
    rw [if_neg hne, add_zero]
    split_ifs with h
    · exact hpB B (h.trans (chanSupp_true A p))
    · exact (pow_pos hlam _).le


/-- The reset channel of the qudits in `A`. -/
noncomputable def resetCh (A : Finset V) : WildeQIT.QChannel (Cfg V d) (Cfg V d) where
  ι := ↥A → ZMod d
  K := resetK A
  complete := resetK_complete A

end L4

namespace L4

/-! ### Channels are linear and trace-norm contractive -/

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma chan_lin (f : SupOp a b) (hf : IsChannel f) (r s : ℂ) (X Y : Matrix a a ℂ) :
    f (r • X + s • Y) = r • f X + s • f Y := by
  obtain ⟨N, hN⟩ := hf
  rw [← hN, ← hN, ← hN]
  unfold WildeQIT.QChannel.apply
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul]

lemma chan_sub (f : SupOp a b) (hf : IsChannel f) (X Y : Matrix a a ℂ) :
    f (X - Y) = f X - f Y := by
  have := chan_lin f hf 1 (-1) X Y
  simp only [one_smul, neg_smul] at this
  rw [sub_eq_add_neg, this, sub_eq_add_neg]

lemma chan_contr (f : SupOp a b) (hf : IsChannel f) (X : Matrix a a ℂ) :
    WildeQIT.traceNorm (f X) ≤ WildeQIT.traceNorm X := by
  obtain ⟨N, hN⟩ := hf
  rw [← hN]
  exact ScalablePassiveQRAM.Device.trace_norm_toolkit.2.2.2.2.1 N X

omit [Fintype b] [DecidableEq b] in
lemma tn_add (X Y : Matrix a a ℂ) :
    WildeQIT.traceNorm (X + Y) ≤ WildeQIT.traceNorm X + WildeQIT.traceNorm Y :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.1 X Y

omit [Fintype b] [DecidableEq b] in
lemma tn_nonneg (X : Matrix a a ℂ) : 0 ≤ WildeQIT.traceNorm X :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.2.2.1 X

omit [Fintype b] [DecidableEq b] in
lemma tn_smul (c : ℂ) (X : Matrix a a ℂ) :
    WildeQIT.traceNorm (c • X) = ‖c‖ * WildeQIT.traceNorm X :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.2.1 c X

omit [Fintype b] [DecidableEq b] in
lemma tn_sub_comm (X Y : Matrix a a ℂ) :
    WildeQIT.traceNorm (X - Y) = WildeQIT.traceNorm (Y - X) := by
  rw [← neg_sub, show -(Y - X) = (-1 : ℂ) • (Y - X) by simp, tn_smul]
  simp

omit [Fintype b] [DecidableEq b] in
lemma tn_tri (X Y Z : Matrix a a ℂ) :
    WildeQIT.traceNorm (X - Z) ≤ WildeQIT.traceNorm (X - Y) + WildeQIT.traceNorm (Y - Z) := by
  have := tn_add (X - Y) (Y - Z)
  rwa [sub_add_sub_cancel] at this

end L4

/-- **Lemma 4.** An FTQL trivial convex set whose decoding map distinguishes two of its states is
not stable. -/
theorem solution {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (S : ∀ k, Set (Op (V k) d)) (hS : IsConvexStates S) (htriv : IsFTQLTrivial S)
    (D : ∀ k, SupOp (Cfg (V k) d) Lg) (hD : IsDecoding D) (ρ₁ ρ₂ : ∀ k, Op (V k) d)
    (h₁ : ∀ k, ρ₁ k ∈ S k) (h₂ : ∀ k, ρ₂ k ∈ S k)
    (hdist : ¬ PolySmall (famSize V) (fun k => trDist (D k (ρ₁ k)) (D k (ρ₂ k)))) :
    ¬ IsStable S D := by
  rintro ⟨R, ⟨hRch, _, hRsmall⟩, lam, hlam, hrec⟩
  obtain ⟨A, CA, σB, hAcard, _, C₃, c₃, hC₃, hc₃, htriv'⟩ := htriv
  set p : ℝ := min 1 (lam ^ CA) with hp
  have hp0 : 0 < p := lt_min one_pos (pow_pos hlam CA)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hpB : ∀ k (B : Finset (V k)), B ⊆ A k → p ≤ lam ^ B.card := by
    intro k B hB
    have hcard : B.card ≤ CA := (Finset.card_le_card hB).trans (hAcard k)
    rcases le_or_gt lam 1 with h1 | h1
    · exact (min_le_right _ _).trans (pow_le_pow_of_le_one hlam.le h1 hcard)
    · exact hp1.trans (one_le_pow₀ h1.le)
  set N : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d) :=
    fun k => (L4.noiseDec (d := d) (A k) p).apply with hN
  have hNmem : ∀ k, N k ∈ LocStoch (V := V k) (d := d) lam :=
    fun k => L4.noise_mem_locStoch (A k) p lam hp0.le hp1 hlam (hpB k)
  obtain ⟨C₁, c₁, hC₁, hc₁, hrec'⟩ := hrec N hNmem
  obtain ⟨C₀, c₀, hC₀, hc₀, hR'⟩ := hRsmall
  apply hdist
  set c : ℝ := min c₀ (min c₁ c₃) with hc
  have hcpos : 0 < c := lt_min hc₀ (lt_min hc₁ hc₃)
  refine ⟨2 * (C₀ + C₁ + C₃) / p, c, by positivity, hcpos, fun k => ?_⟩
  set ε : ℝ := ((famSize V k : ℝ) + 1) ^ (-c) with hε
  have hbase : (1 : ℝ) ≤ (famSize V k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ famSize V k := Nat.cast_nonneg _
    linarith
  have hmono : ∀ c' : ℝ, c ≤ c' → ((famSize V k : ℝ) + 1) ^ (-c') ≤ ε := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hε0 : 0 ≤ ε := Real.rpow_nonneg (by linarith) _
  -- the data at level `k`
  have hDk := hD k
  have hRk := hRch k
  obtain ⟨ρA₁, hρA₁, ht₁⟩ := htriv' k (ρ₁ k) (h₁ k)
  obtain ⟨ρA₂, hρA₂, ht₂⟩ := htriv' k (ρ₂ k) (h₂ k)
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : Op (V k) d → Op (V k) d,
      Φ = fun X => (L4.resetCh (d := d) (A k)).apply X := ⟨_, rfl⟩
  have hΦ : IsChannel Φ := ⟨L4.resetCh (A k), fun X => by rw [hΦdef]⟩
  have hΦτ : Φ (tensorSplit (A k) ρA₁ (σB k)) = Φ (tensorSplit (A k) ρA₂ (σB k)) := by
    rw [hΦdef]
    ext x y
    show (∑ c : ↥(A k) → ZMod d, L4.resetK (A k) c * tensorSplit (A k) ρA₁ (σB k) *
        (L4.resetK (A k) c)ᴴ) x y =
      (∑ c : ↥(A k) → ZMod d, L4.resetK (A k) c * tensorSplit (A k) ρA₂ (σB k) *
        (L4.resetK (A k) c)ᴴ) x y
    rw [L4.reset_tensorSplit, L4.reset_tensorSplit, hρA₁.2, hρA₂.2]
  have hNapply : ∀ X, N k X = ((1 - p : ℝ) : ℂ) • X + ((p : ℝ) : ℂ) • Φ X := by
    intro X
    rw [hΦdef]
    exact L4.noiseDec_apply (A k) p X
  have hDRN : ∀ X, D k (R k (N k X)) =
      ((1 - p : ℝ) : ℂ) • D k (R k X) + ((p : ℝ) : ℂ) • D k (R k (Φ X)) := by
    intro X
    rw [hNapply, L4.chan_lin _ hRk, L4.chan_lin _ hDk]
  have hc1 : c ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : c ≤ c₀ := min_le_left _ _
  have e01 : WildeQIT.traceNorm (D k (R k (ρ₁ k)) - D k (ρ₁ k)) ≤ C₀ * ε :=
    (hR' k _ (h₁ k)).trans (mul_le_mul_of_nonneg_left (hmono c₀ hc0) hC₀.le)
  have e02 : WildeQIT.traceNorm (D k (R k (ρ₂ k)) - D k (ρ₂ k)) ≤ C₀ * ε :=
    (hR' k _ (h₂ k)).trans (mul_le_mul_of_nonneg_left (hmono c₀ hc0) hC₀.le)
  have e11 : WildeQIT.traceNorm (D k (ρ₁ k) - D k (R k (N k (ρ₁ k)))) ≤ C₁ * ε :=
    (hrec' k _ (h₁ k)).trans (mul_le_mul_of_nonneg_left (hmono c₁ hc1) hC₁.le)
  have e12 : WildeQIT.traceNorm (D k (ρ₂ k) - D k (R k (N k (ρ₂ k)))) ≤ C₁ * ε :=
    (hrec' k _ (h₂ k)).trans (mul_le_mul_of_nonneg_left (hmono c₁ hc1) hC₁.le)
  have t1 : WildeQIT.traceNorm (ρ₁ k - tensorSplit (A k) ρA₁ (σB k)) ≤ C₃ * ε :=
    ht₁.trans (mul_le_mul_of_nonneg_left (hmono c₃ hc3) hC₃.le)
  have t2 : WildeQIT.traceNorm (ρ₂ k - tensorSplit (A k) ρA₂ (σB k)) ≤ C₃ * ε :=
    ht₂.trans (mul_le_mul_of_nonneg_left (hmono c₃ hc3) hC₃.le)
  -- the reset branch
  have hreset : WildeQIT.traceNorm (D k (R k (Φ (ρ₁ k))) - D k (R k (Φ (ρ₂ k)))) ≤
      C₃ * ε + C₃ * ε := by
    rw [← L4.chan_sub _ hDk, ← L4.chan_sub _ hRk]
    refine (L4.chan_contr _ hDk _).trans ((L4.chan_contr _ hRk _).trans ?_)
    have hsplit : Φ (ρ₁ k) - Φ (ρ₂ k) = Φ (ρ₁ k - tensorSplit (A k) ρA₁ (σB k)) +
        Φ (tensorSplit (A k) ρA₂ (σB k) - ρ₂ k) := by
      rw [L4.chan_sub _ hΦ, L4.chan_sub _ hΦ, hΦτ]
      abel
    rw [hsplit]
    refine (L4.tn_add _ _).trans (add_le_add ((L4.chan_contr _ hΦ _).trans t1)
      ((L4.chan_contr _ hΦ _).trans ?_))
    rw [L4.tn_sub_comm]; exact t2
  -- the identity branch
  have hid : WildeQIT.traceNorm (D k (R k (ρ₁ k)) - D k (R k (ρ₂ k))) ≤
      C₀ * ε + WildeQIT.traceNorm (D k (ρ₁ k) - D k (ρ₂ k)) + C₀ * ε := by
    have a1 := L4.tn_tri (D k (R k (ρ₁ k))) (D k (ρ₁ k)) (D k (R k (ρ₂ k)))
    have a2 := L4.tn_tri (D k (ρ₁ k)) (D k (ρ₂ k)) (D k (R k (ρ₂ k)))
    have a3 := L4.tn_sub_comm (D k (ρ₂ k)) (D k (R k (ρ₂ k)))
    linarith
  -- the noisy branch
  have hnoisy : WildeQIT.traceNorm (D k (R k (N k (ρ₁ k))) - D k (R k (N k (ρ₂ k)))) ≤
      (1 - p) * (C₀ * ε + WildeQIT.traceNorm (D k (ρ₁ k) - D k (ρ₂ k)) + C₀ * ε) +
        p * (C₃ * ε + C₃ * ε) := by
    rw [hDRN, hDRN]
    have e : ((1 - p : ℝ) : ℂ) • D k (R k (ρ₁ k)) + ((p : ℝ) : ℂ) • D k (R k (Φ (ρ₁ k))) -
        (((1 - p : ℝ) : ℂ) • D k (R k (ρ₂ k)) + ((p : ℝ) : ℂ) • D k (R k (Φ (ρ₂ k)))) =
        ((1 - p : ℝ) : ℂ) • (D k (R k (ρ₁ k)) - D k (R k (ρ₂ k))) +
          ((p : ℝ) : ℂ) • (D k (R k (Φ (ρ₁ k))) - D k (R k (Φ (ρ₂ k)))) := by
      rw [smul_sub, smul_sub]; abel
    rw [e]
    refine (L4.tn_add _ _).trans ?_
    rw [L4.tn_smul, L4.tn_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hp0.le]
    exact add_le_add (mul_le_mul_of_nonneg_left hid (by linarith))
      (mul_le_mul_of_nonneg_left hreset hp0.le)
  -- assemble
  have hmain : WildeQIT.traceNorm (D k (ρ₁ k) - D k (ρ₂ k)) ≤
      C₁ * ε + ((1 - p) * (C₀ * ε + WildeQIT.traceNorm (D k (ρ₁ k) - D k (ρ₂ k)) + C₀ * ε) +
        p * (C₃ * ε + C₃ * ε)) + C₁ * ε := by
    have b1 := L4.tn_tri (D k (ρ₁ k)) (D k (R k (N k (ρ₁ k)))) (D k (ρ₂ k))
    have b2 := L4.tn_tri (D k (R k (N k (ρ₁ k)))) (D k (R k (N k (ρ₂ k)))) (D k (ρ₂ k))
    have b3 := L4.tn_sub_comm (D k (R k (N k (ρ₂ k)))) (D k (ρ₂ k))
    linarith
  show trDist (D k (ρ₁ k)) (D k (ρ₂ k)) ≤ 2 * (C₀ + C₁ + C₃) / p * ε
  unfold trDist
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  have hx0 := L4.tn_nonneg (D k (ρ₁ k) - D k (ρ₂ k))
  nlinarith [mul_nonneg hC₀.le hε0, mul_nonneg hC₁.le hε0, mul_nonneg hC₃.le hε0, hp1]
