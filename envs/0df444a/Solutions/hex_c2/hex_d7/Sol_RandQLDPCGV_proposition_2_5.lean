-- Prove2me | solution 1 for RandQLDPCGV.proposition_2_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:14:25.553697+00:00
-- url     : https://prove2.me/submissions/7f37c6bb-21f5-4749-b76b-a22a4efe49e7

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

open RandQLDPCGV
namespace P25

variable {p : ℕ}

lemma symp_apply {ι : Type*} [Fintype ι] (v w : QV p ι) :
    symp v w = ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1) := rfl

lemma symp_antisymm {ι : Type*} [Fintype ι] (v w : QV p ι) : symp v w = - symp w v := by
  rw [symp_apply, symp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma symp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : QV p ι) (i : ι)
    (x : ZMod p × ZMod p) : symp v (Pi.single i x) = (v i).1 * x.2 - (v i).2 * x.1 := by
  rw [symp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma symp_nondeg {ι : Type*} [Fintype ι] :
    (symp : LinearMap.BilinForm (ZMod p) (QV p ι)).Nondegenerate := by
  classical
  have left : ∀ v : QV p ι, (∀ w, symp v w = 0) → v = 0 := by
    intro v hv
    funext i
    have h1 := hv (Pi.single i (0, 1))
    have h2 := hv (Pi.single i (1, 0))
    rw [symp_single] at h1 h2
    simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    ext
    · simpa using h1
    · simpa using h2
  refine ⟨left, fun w hw => left w fun v => ?_⟩
  rw [symp_antisymm, hw v, neg_zero]

lemma finrank_QV [Fact p.Prime] {ι : Type*} [Fintype ι] :
    Module.finrank (ZMod p) (QV p ι) = 2 * Fintype.card ι := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod]
  ring

lemma finrank_sympPerp [Fact p.Prime] {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) :
    Module.finrank (ZMod p) (sympPerp L) = 2 * Fintype.card ι - Module.finrank (ZMod p) L := by
  have := LinearMap.BilinForm.finrank_orthogonal (symp_nondeg (p := p) (ι := ι)) L
  rw [finrank_QV] at this
  exact this

lemma symp_blocks {κ ν : Type*} [Fintype κ] [Fintype ν] (w z : QV p (κ × ν)) :
    symp w z = ∑ i, symp (block w i) (block z i) := by
  rw [symp_apply, Fintype.sum_prod_type]
  rfl

lemma mem_sympPerp {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    v ∈ sympPerp L ↔ ∀ u ∈ L, symp u v = 0 := Iff.rfl

lemma mem_innerSum {κ ν : Type*} [Fintype κ] [Fintype ν] (L : κ → Submodule (ZMod p) (QV p ν))
    (v : QV p (κ × ν)) : v ∈ innerSum L ↔ ∀ i, block v i ∈ L i := by
  simp only [innerSum, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

lemma block_Phi {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    (φ : κ → (QV p μ →ₗ[ZMod p] QV p ν)) (u : QV p (κ × μ)) (i : κ) :
    block (PhiMap φ u) i = φ i (block u i) := by
  funext t
  simp [PhiMap, block, blockMap]
  rfl

lemma block_add {κ μ : Type*} (v w : QV p (κ × μ)) (i : κ) :
    block (v + w) i = block v i + block w i := rfl

lemma wt_blocks {κ ν : Type*} [Fintype κ] [Fintype ν] (v : QV p (κ × ν)) :
    wt v = ∑ i, wt (block v i) := by
  classical
  unfold wt
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]
  rfl

lemma cosetWt_le {ι : Type*} [Fintype ι] (M : Submodule (ZMod p) (QV p ι)) (v : QV p ι)
    (a : M) : cosetWt wt M v ≤ wt (v + (a : QV p ι)) :=
  ciInf_le (OrderBot.bddBelow _) a

lemma cosetWt_mem {ι : Type*} [Fintype ι] (M : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    ∃ a : M, cosetWt wt M v = wt (v + (a : QV p ι)) := by
  obtain ⟨a, ha⟩ := Nat.sInf_mem (Set.range_nonempty (fun a : M => wt (v + (a : QV p ι))))
  exact ⟨a, ha.symm⟩

section Concat

variable {n m ninn : ℕ} (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m)))
  (L : Fin n → Submodule (ZMod p) (QV p (Fin ninn)))
  (φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)))

lemma symp_pair (hφ : ∀ i, IsInnerEncoding (L i) (φ i)) (a b : QV p (Fin n × Fin ninn))
    (ha : a ∈ innerSum L) (hb : b ∈ innerSum L) (u u' : QV p (Fin n × Fin m)) :
    symp (a + PhiMap φ u) (b + PhiMap φ u') = symp u u' := by
  rw [symp_blocks, symp_blocks]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [block_add, block_add, block_Phi, block_Phi]
  have hai := (mem_innerSum L a).mp ha i
  have hbi := (mem_innerSum L b).mp hb i
  have h1 : symp (block a i) (block b i) = 0 :=
    (mem_sympPerp _ _).mp ((hφ i).1 hbi) _ hai
  have h2 : symp (block a i) (φ i (block u' i)) = 0 :=
    (mem_sympPerp _ _).mp ((hφ i).2.2.2.1 _) _ hai
  have h3 : symp (φ i (block u i)) (block b i) = 0 := by
    rw [symp_antisymm, (mem_sympPerp _ _).mp ((hφ i).2.2.2.1 _) _ hbi, neg_zero]
  simp only [map_add, LinearMap.add_apply]
  rw [h1, h2, h3, (hφ i).2.2.1]
  ring

lemma phi_inner (hφ : ∀ i, IsInnerEncoding (L i) (φ i)) (u : QV p (Fin n × Fin m))
    (hu : PhiMap φ u ∈ innerSum L) : u = 0 := by
  funext iℓ
  obtain ⟨i, ℓ⟩ := iℓ
  have h := (mem_innerSum L _).mp hu i
  rw [block_Phi] at h
  have := (hφ i).2.2.2.2 _ h
  exact congrFun this ℓ

lemma decomp [Fact p.Prime] (hφ : ∀ i, IsInnerEncoding (L i) (φ i)) (v : QV p (Fin n × Fin ninn))
    (hv : v ∈ sympPerp (concat Lout L φ)) :
    ∃ A ∈ innerSum L, ∃ y ∈ sympPerp Lout, v = A + PhiMap φ y := by
  classical
  have hblock : ∀ i, block v i ∈ sympPerp (L i) := by
    intro i
    rw [mem_sympPerp]
    intro l hl
    let e : QV p (Fin n × Fin ninn) := fun jt => if jt.1 = i then l jt.2 else 0
    have he : e ∈ concat Lout L φ := by
      apply Submodule.mem_sup_left
      rw [mem_innerSum]
      intro j
      by_cases hj : j = i
      · subst hj
        convert hl using 1
        funext t
        simp [block, e]
      · convert (L j).zero_mem using 1
        funext t
        simp [block, e, hj]
    have h0 := (mem_sympPerp _ v).mp hv e he
    rw [symp_blocks, Finset.sum_eq_single i] at h0
    · have hbe : block e i = l := by
        funext t
        simp [block, e]
      rw [hbe] at h0
      exact h0
    · intro j _ hj
      have : block e j = 0 := by
        funext t
        simp [block, e, hj]
      rw [this, map_zero, LinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hdecomp : ∀ i, sympPerp (L i) = L i ⊔ LinearMap.range (φ i) := by
    intro i
    obtain ⟨hiso, hdim, -, himg, hinj⟩ := hφ i
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hiso (by rintro _ ⟨y, rfl⟩; exact himg y)
    · have hinj' : Function.Injective (φ i) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro y hy
        exact hinj y (by rw [LinearMap.mem_ker.mp hy]; exact (L i).zero_mem)
      have hdisj : L i ⊓ LinearMap.range (φ i) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hxL, ⟨y, rfl⟩⟩
        rw [hinj y hxL, map_zero]
      have hrange : Module.finrank (ZMod p) (LinearMap.range (φ i)) = 2 * m := by
        rw [LinearMap.finrank_range_of_inj hinj', finrank_QV, Fintype.card_fin]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (L i) (LinearMap.range (φ i))
      rw [hdisj, finrank_bot, add_zero, hrange] at hsup
      rw [finrank_sympPerp, Fintype.card_fin, hsup]
      simp only [Fintype.card_fin] at hdim
      omega
  have hex : ∀ i, ∃ a ∈ L i, ∃ yi : QV p (Fin m), block v i = a + φ i yi := by
    intro i
    have h := hblock i
    rw [hdecomp i, Submodule.mem_sup] at h
    obtain ⟨a, ha, w, ⟨yi, rfl⟩, hsum⟩ := h
    exact ⟨a, ha, yi, hsum.symm⟩
  choose a ha yv hyv using hex
  set y : QV p (Fin n × Fin m) := fun iℓ => yv iℓ.1 iℓ.2 with hy
  set A : QV p (Fin n × Fin ninn) := fun it => a it.1 it.2 with hA
  have hAin : A ∈ innerSum L := by
    rw [mem_innerSum]
    intro i
    exact ha i
  have hblock_y : ∀ i, block y i = yv i := fun i => rfl
  have hv_eq : v = A + PhiMap φ y := by
    funext it
    obtain ⟨i, t⟩ := it
    have h1 := congrFun (hyv i) t
    have h2 := congrFun (block_Phi φ y i) t
    simp only [block] at h1 h2
    rw [Pi.add_apply, h2, hblock_y i]
    simpa [hA] using h1
  refine ⟨A, hAin, y, ?_, hv_eq⟩
  rw [mem_sympPerp]
  intro u hu
  have hPu : PhiMap φ u ∈ concat Lout L φ :=
    Submodule.mem_sup_right (Submodule.mem_map_of_mem hu)
  have h0 := (mem_sympPerp _ v).mp hv _ hPu
  rw [hv_eq, ← zero_add (PhiMap φ u)] at h0
  rw [symp_pair L φ hφ 0 A (innerSum L).zero_mem hAin u y] at h0
  exact h0

end Concat

end P25

/-- Proposition 2.5 (arXiv:2610.02648v1, p. 9): the concatenated subspace is isotropic,
`L_con^{⊥sym} = L_inn ⊕ Φ(L_out^{⊥sym})`, it is an `[[n n_inn, mk]]_p` code, and its (`p`-ary)
distance is `min_{y ∈ L_out^{⊥sym} \ L_out} ‖Φ(y)‖_{L_inn} = min_y ∑_i ‖φ_i(y_i)‖_{L_i}`. -/
theorem solution {p : ℕ} [Fact p.Prime] {n m ninn k : ℕ}
    (Lout : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hLout : IsStabCode Lout k)
    (L : Fin n → Submodule (ZMod p) (QV p (Fin ninn)))
    (φ : Fin n → (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)))
    (hφ : ∀ i, IsInnerEncoding (L i) (φ i)) :
    IsIsotropic (concat Lout L φ) ∧
    sympPerp (concat Lout L φ) = innerSum L ⊔ (sympPerp Lout).map (PhiMap φ) ∧
    Module.finrank (ZMod p) (concat Lout L φ) + m * k = n * ninn ∧
    codeDist wt (concat Lout L φ) =
      ⨅ y ∈ logicals Lout, ((cosetWt wt (innerSum L) (PhiMap φ y) : ℕ) : ℕ∞) ∧
    (⨅ y ∈ logicals Lout, ((cosetWt wt (innerSum L) (PhiMap φ y) : ℕ) : ℕ∞)) =
      ⨅ y ∈ logicals Lout, ((∑ i, cosetWt wt (L i) (φ i (block y i)) : ℕ) : ℕ∞) := by
  classical
  -- isotropy
  have hiso : IsIsotropic (concat Lout L φ) := by
    intro v hv
    rw [P25.mem_sympPerp]
    intro w hw
    obtain ⟨b, hb, x, hx, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨a, ha, x', hx', rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx'
    rw [P25.symp_pair L φ hφ b a hb ha u' u]
    exact (P25.mem_sympPerp _ _).mp (hLout.1 hu) u' hu'
  -- the symplectic complement
  have hperp : sympPerp (concat Lout L φ) = innerSum L ⊔ (sympPerp Lout).map (PhiMap φ) := by
    apply le_antisymm
    · intro v hv
      obtain ⟨A, hA, y, hy, rfl⟩ := P25.decomp Lout L φ hφ v hv
      exact Submodule.add_mem_sup hA (Submodule.mem_map_of_mem hy)
    · intro v hv
      obtain ⟨b, hb, x, hx, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [P25.mem_sympPerp]
      intro w hw
      obtain ⟨a, ha, x', hx', rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx'
      rw [P25.symp_pair L φ hφ a b ha hb u y]
      exact (P25.mem_sympPerp _ _).mp hy u hu
  -- dimensions
  have hinj : Function.Injective (PhiMap φ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    exact P25.phi_inner L φ hφ u (by rw [LinearMap.mem_ker.mp hu]; exact (innerSum L).zero_mem)
  have hdisj : ∀ M : Submodule (ZMod p) (QV p (Fin n × Fin m)),
      innerSum L ⊓ M.map (PhiMap φ) = ⊥ := by
    intro M
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨u, -, rfl⟩ := Submodule.mem_map.mp hx2
    rw [P25.phi_inner L φ hφ u hx1, map_zero]
  have hfmap : ∀ M : Submodule (ZMod p) (QV p (Fin n × Fin m)),
      Module.finrank (ZMod p) (M.map (PhiMap φ)) = Module.finrank (ZMod p) M := by
    intro M
    exact (Submodule.equivMapOfInjective _ hinj M).finrank_eq.symm
  have hfsup : ∀ M : Submodule (ZMod p) (QV p (Fin n × Fin m)),
      Module.finrank (ZMod p) ↥(innerSum L ⊔ M.map (PhiMap φ)) =
        Module.finrank (ZMod p) (innerSum L) + Module.finrank (ZMod p) M := by
    intro M
    have := Submodule.finrank_sup_add_finrank_inf_eq (innerSum L) (M.map (PhiMap φ))
    rw [hdisj M, finrank_bot, add_zero, hfmap M] at this
    exact this
  have hdim : Module.finrank (ZMod p) (concat Lout L φ) + m * k = n * ninn := by
    have h1 : Module.finrank (ZMod p) (concat Lout L φ) =
        Module.finrank (ZMod p) (innerSum L) + Module.finrank (ZMod p) Lout := hfsup Lout
    have h2 := hfsup (sympPerp Lout)
    rw [← hperp] at h2
    have h3 := P25.finrank_sympPerp (concat Lout L φ)
    have h4 := P25.finrank_sympPerp Lout
    have h5 : Module.finrank (ZMod p) (concat Lout L φ) ≤ 2 * Fintype.card (Fin n × Fin ninn) := by
      rw [← P25.finrank_QV (p := p) (ι := Fin n × Fin ninn)]
      exact Submodule.finrank_le _
    have h6 : Module.finrank (ZMod p) Lout ≤ 2 * Fintype.card (Fin n × Fin m) := by
      rw [← P25.finrank_QV (p := p) (ι := Fin n × Fin m)]
      exact Submodule.finrank_le _
    have h7 := hLout.2
    simp only [Fintype.card_fin, Fintype.card_prod] at h3 h4 h5 h6 h7
    rw [mul_comm m n] at h7
    generalize Module.finrank (ZMod p) (concat Lout L φ) = c at *
    generalize Module.finrank (ZMod p) (sympPerp (concat Lout L φ)) = s at *
    generalize Module.finrank (ZMod p) (innerSum L) = I at *
    generalize Module.finrank (ZMod p) Lout = l at *
    generalize Module.finrank (ZMod p) (sympPerp Lout) = sl at *
    generalize n * ninn = N1 at *
    generalize n * m = N2 at *
    generalize m * k = K at *
    omega
  -- logicals of the concatenated code
  have hlog_iff : ∀ (a : QV p (Fin n × Fin ninn)) (y : QV p (Fin n × Fin m)), a ∈ innerSum L →
      (a + PhiMap φ y ∈ concat Lout L φ ↔ y ∈ Lout) := by
    intro a y ha
    constructor
    · intro hmem
      obtain ⟨b, hb, x, hx, hbx⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
      have h : PhiMap φ (y - u) ∈ innerSum L := by
        have e : PhiMap φ (y - u) = b - a := by
          rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm]
          exact hbx.symm
        rw [e]
        exact Submodule.sub_mem _ hb ha
      have := P25.phi_inner L φ hφ _ h
      rw [sub_eq_zero] at this
      rw [this]
      exact hu
    · intro hy
      exact Submodule.add_mem_sup ha (Submodule.mem_map_of_mem hy)
  have hdist : codeDist wt (concat Lout L φ) =
      ⨅ y ∈ logicals Lout, ((cosetWt wt (innerSum L) (PhiMap φ y) : ℕ) : ℕ∞) := by
    apply le_antisymm
    · apply le_iInf₂
      intro y hy
      obtain ⟨a, ha⟩ := P25.cosetWt_mem (innerSum L) (PhiMap φ y)
      rw [ha]
      unfold codeDist
      refine iInf₂_le (PhiMap φ y + a) ⟨?_, ?_⟩
      · rw [hperp]
        exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem hy.1))
          (Submodule.mem_sup_left a.2)
      · rw [add_comm]
        exact fun h => hy.2 ((hlog_iff a y a.2).mp h)
    · unfold codeDist
      apply le_iInf₂
      intro v hv
      obtain ⟨A, hA, y, hy, rfl⟩ := P25.decomp Lout L φ hφ v hv.1
      have hyL : y ∉ Lout := fun h => hv.2 ((hlog_iff A y hA).mpr h)
      calc (⨅ y ∈ logicals Lout, ((cosetWt wt (innerSum L) (PhiMap φ y) : ℕ) : ℕ∞))
          ≤ ((cosetWt wt (innerSum L) (PhiMap φ y) : ℕ) : ℕ∞) := iInf₂_le y ⟨hy, hyL⟩
        _ ≤ (wt (A + PhiMap φ y) : ℕ∞) := by
            have := P25.cosetWt_le (innerSum L) (PhiMap φ y) ⟨A, hA⟩
            rw [add_comm] at this
            exact_mod_cast this
  -- the coset weight splits over the blocks
  have hcos_split : ∀ y : QV p (Fin n × Fin m),
      cosetWt wt (innerSum L) (PhiMap φ y) = ∑ i, cosetWt wt (L i) (φ i (block y i)) := by
    intro y
    apply le_antisymm
    · have hex : ∀ i, ∃ a : L i, cosetWt wt (L i) (φ i (block y i)) =
          wt (φ i (block y i) + (a : QV p (Fin ninn))) := fun i => P25.cosetWt_mem (L i) _
      choose a ha using hex
      let A : QV p (Fin n × Fin ninn) := fun it => (a it.1 : QV p (Fin ninn)) it.2
      have hA : A ∈ innerSum L := (P25.mem_innerSum L A).mpr fun i => (a i).2
      calc cosetWt wt (innerSum L) (PhiMap φ y) ≤ wt (PhiMap φ y + A) :=
            P25.cosetWt_le _ _ ⟨A, hA⟩
        _ = ∑ i, wt (block (PhiMap φ y + A) i) := P25.wt_blocks _
        _ = ∑ i, cosetWt wt (L i) (φ i (block y i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ha i, P25.block_add, P25.block_Phi]
            rfl
    · obtain ⟨a0, ha0⟩ := P25.cosetWt_mem (innerSum L) (PhiMap φ y)
      rw [ha0, P25.wt_blocks]
      apply Finset.sum_le_sum
      intro i _
      rw [P25.block_add, P25.block_Phi]
      exact P25.cosetWt_le (L i) _ ⟨block (a0 : QV p (Fin n × Fin ninn)) i,
        (P25.mem_innerSum L _).mp a0.2 i⟩
  refine ⟨hiso, hperp, hdim, hdist, ?_⟩
  simp only [hcos_split]
