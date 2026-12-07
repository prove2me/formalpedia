-- Prove2me | solution 1 for CityKW.kw_sim_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:26:59.462684+00:00
-- url     : https://prove2.me/submissions/4da86896-c066-4bec-a786-eae14408ce10

import Mathlib
import Definitions.hex_cd.hex_b3.Def_CityKW

open scoped ENNReal
open CityKW CryptologyCity

namespace KWSimPf

variable {G : Type*} [Group G] {p : ℕ}

lemma pw_add [NeZero p] (a : G) (ha : a ^ p = 1) (u w : ZMod p) :
    a ^ (u + w).val = a ^ u.val * a ^ w.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (u.val + w.val) p, pow_add, pow_mul, ha, one_pow, mul_one]

lemma pw_mul [NeZero p] (a : G) (ha : a ^ p = 1) (u w : ZMod p) :
    (a ^ u.val) ^ w.val = a ^ (u * w).val := by
  rw [← pow_mul, ZMod.val_mul]
  conv_lhs => rw [← Nat.mod_add_div (u.val * w.val) p, pow_add, pow_mul, ha, one_pow, mul_one]

lemma gpow_injective {g : G} [NeZero p] (hg : orderOf g = p) :
    Function.Injective fun z : ZMod p => g ^ z.val := by
  intro a b hab
  apply ZMod.val_injective
  refine pow_injOn_Iio_orderOf ?_ ?_ hab <;> simp [Set.mem_Iio, hg, ZMod.val_lt]

lemma map_uniform_of_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : α → β} (hf : Function.Bijective f) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  classical
  let e := Equiv.ofBijective f hf
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · have hb : f (e.symm b) = b := e.apply_symm_apply b
    simp [PMF.uniformOfFintype_apply, Fintype.card_congr e, hb]
  · intro a ha
    have : b ≠ f a := fun h => ha (by rw [h]; exact (e.symm_apply_apply a).symm)
    simp [this]

/-- `E μ F = Σ μ(a) F(a)`. -/
noncomputable def E {α : Type*} (μ : PMF α) (F : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, μ a * F a

lemma E_bind {α β : Type*} (μ : PMF α) (f : α → PMF β) (F : β → ℝ≥0∞) :
    E (μ.bind f) F = E μ fun a => E (f a) F := by
  unfold E
  simp only [PMF.bind_apply]
  calc ∑' b, (∑' a, μ a * f a b) * F b = ∑' b, ∑' a, μ a * (f a b * F b) := by
        refine tsum_congr fun b => ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun a => by ring
    _ = ∑' a, ∑' b, μ a * (f a b * F b) := ENNReal.tsum_comm
    _ = ∑' a, μ a * ∑' b, f a b * F b := tsum_congr fun a => ENNReal.tsum_mul_left

lemma E_pure {α : Type*} (a : α) (F : α → ℝ≥0∞) : E (PMF.pure a) F = F a := by
  unfold E
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

lemma E_map {α β : Type*} (μ : PMF α) (f : α → β) (F : β → ℝ≥0∞) :
    E (μ.map f) F = E μ (F ∘ f) := by
  rw [PMF.map, E_bind]; simp [E_pure, Function.comp_def]

lemma E_const {α : Type*} (μ : PMF α) (c : ℝ≥0∞) : E μ (fun _ => c) = c := by
  unfold E; rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

lemma E_mono {α : Type*} (μ : PMF α) {F F' : α → ℝ≥0∞} (h : ∀ a, F a ≤ F' a) :
    E μ F ≤ E μ F' :=
  ENNReal.tsum_le_tsum fun a => by gcongr; exact h a

lemma E_mono_supp {α : Type*} (μ : PMF α) {F F' : α → ℝ≥0∞}
    (h : ∀ a ∈ μ.support, F a ≤ F' a) : E μ F ≤ E μ F' := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · gcongr; exact h a ha
  · rw [(PMF.apply_eq_zero_iff μ a).2 ha]; simp

lemma E_le_one {α : Type*} (μ : PMF α) {F : α → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : E μ F ≤ 1 :=
  (E_mono μ h).trans (E_const μ 1).le

lemma E_add {α : Type*} (μ : PMF α) (F F' : α → ℝ≥0∞) :
    E μ (fun a => F a + F' a) = E μ F + E μ F' := by
  unfold E; rw [← ENNReal.tsum_add]; exact tsum_congr fun a => by ring

lemma apply_eq_E {α β : Type*} (μ : PMF α) (f : α → PMF β) (b : β) :
    (μ.bind f) b = E μ fun a => f a b := PMF.bind_apply _ _ _

lemma E_comm {α β : Type*} (μ : PMF α) (μ' : PMF β) (F : α → β → ℝ≥0∞) :
    E μ (fun a => E μ' (F a)) = E μ' (fun b => E μ (fun a => F a b)) := by
  unfold E
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

lemma E_uniform_add [NeZero p] (c : ZMod p) (F : ZMod p → ℝ≥0∞) :
    E (PMF.uniformOfFintype (ZMod p)) (fun s => F (s + c)) = E (PMF.uniformOfFintype (ZMod p)) F := by
  have hb : Function.Bijective fun s : ZMod p => s + c := (Equiv.addRight c).bijective
  have := E_map (PMF.uniformOfFintype (ZMod p)) (fun s => s + c) F
  rw [map_uniform_of_bijective hb] at this
  rw [this]; rfl

lemma E_uniform_zmod [NeZero p] (F : ZMod p → ℝ≥0∞) :
    E (PMF.uniformOfFintype (ZMod p)) F = ∑ s, (p : ℝ≥0∞)⁻¹ * F s := by
  unfold E; rw [tsum_fintype]; simp [PMF.uniformOfFintype_apply, ZMod.card]

section Tables

variable {M : Type*} [DecidableEq G] [DecidableEq M]

omit [Group G] in
lemma lookup_cons {β : Type*} (y y' : (G × G) × M) (b : β) (T : List (((G × G) × M) × β)) :
    ((y', b) :: T).lookup y = if y = y' then some b else T.lookup y := by
  by_cases h : y = y'
  · have : (y == y') = true := by simpa using h
    simp [List.lookup, this, h]
  · have : (y == y') = false := by simpa using h
    simp [List.lookup, this, h]

lemma mem_keys_of_lookup {β : Type*} (T : List (((G × G) × M) × β)) (y : (G × G) × M)
    (h : (T.lookup y).isSome = true) : y ∈ T.map Prod.fst := by
  induction T with
  | nil => simp [List.lookup] at h
  | cons ent T ih =>
    obtain ⟨y', b⟩ := ent
    rw [lookup_cons] at h
    split_ifs at h with hy
    · simp [hy]
    · exact List.mem_cons_of_mem _ (ih h)

/-- A uniformly random point `(g^r, h^r)` hits the table with probability at most `|T| / p`. -/
lemma collide_le {g : G} [NeZero p] (hg : orderOf g = p) (h : G) (T : KWTable G M p) (m : M) :
    (E (PMF.uniformOfFintype (ZMod p)) fun r =>
      if (T.lookup ((g ^ r.val, h ^ r.val), m)).isSome then 1 else 0) ≤
        T.length * (p : ℝ≥0∞)⁻¹ := by
  classical
  rw [E_uniform_zmod]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  gcongr
  set K := (T.map fun ent => ent.1.1.1).toFinset
  have hK : K.card ≤ T.length := (List.toFinset_card_le _).trans (by simp)
  have hinj : Set.InjOn (fun s : ZMod p => g ^ s.val)
      (Finset.univ.filter fun s : ZMod p => (T.lookup ((g ^ s.val, h ^ s.val), m)).isSome = true) := by
    intro a _ b _ hab
    exact gpow_injective hg hab
  have hmaps : ∀ s ∈ Finset.univ.filter
      fun s : ZMod p => (T.lookup ((g ^ s.val, h ^ s.val), m)).isSome = true,
      (fun s : ZMod p => g ^ s.val) s ∈ K := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have := mem_keys_of_lookup T _ hs.2
    simp only [K, List.mem_toFinset, List.mem_map]
    obtain ⟨ent, hent, he⟩ := List.mem_map.1 this
    exact ⟨ent, hent, by rw [he]⟩
  exact_mod_cast (Finset.card_le_card_of_injOn _ hmaps hinj).trans hK

end Tables

section Coupling

variable {M : Type*} [DecidableEq G] [DecidableEq M]

/-- Final verification indicator. -/
noncomputable def fin (g h X Y : G) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (out : (M × G × G × ZMod p) × KWTable G M p × List M) : ℝ≥0∞ :=
  ((kwRO C hC out.2.1 ((out.1.2.1, out.1.2.2.1), out.1.1)).map fun eT =>
    cpAccepts g h X Y out.1.2.1 out.1.2.2.1 eT.1 out.1.2.2.2 && !(out.2.2.contains out.1.1)) true

lemma coupling {g : G} [NeZero p] (hg : orderOf g = p) (h : G) (hh : h ^ p = 1)
    (C : Finset (ZMod p)) (hC : C.Nonempty) (x : ZMod p) (P : KWProg G M p) :
    ∀ qh qs, P.Within qh qs → ∀ (T : KWTable G M p) (Q : List M),
      E (P.runReal g h p C hC x T Q) (fin g h (g ^ x.val) (h ^ x.val) C hC) ≤
        E (P.runSim g h (g ^ x.val) (h ^ x.val) p C hC T Q)
          (fin g h (g ^ x.val) (h ^ x.val) C hC) +
        ((qs * (T.length + qh + qs) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
  induction P with
  | done m u w s =>
    intro qh qs _ T Q
    simp only [KWProg.runReal, KWProg.runSim, E_pure]
    exact le_self_add
  | hash u w m k ih =>
    intro qh qs hW T Q
    obtain ⟨hpos, hW'⟩ := hW
    simp only [KWProg.runReal, KWProg.runSim, E_bind]
    have hT : ∀ eT ∈ (kwRO C hC T ((u, w), m)).support, eT.2.length ≤ T.length + 1 := by
      intro eT heT
      unfold kwRO at heT
      split at heT
      · rw [PMF.support_pure] at heT; rw [heT]; simp
      · rw [PMF.support_map] at heT
        obtain ⟨e, _, rfl⟩ := heT; simp
    calc _ ≤ E (kwRO C hC T ((u, w), m)) (fun eT =>
          E ((k eT.1).runSim g h (g ^ x.val) (h ^ x.val) p C hC eT.2 Q)
            (fin g h (g ^ x.val) (h ^ x.val) C hC) +
          ((qs * (T.length + qh + qs) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹) := by
          refine E_mono_supp _ fun eT heT => (ih eT.1 (qh - 1) qs (hW' _) eT.2 Q).trans ?_
          have := hT eT heT
          have h2 : qs * (eT.2.length + (qh - 1) + qs) ≤ qs * (T.length + qh + qs) :=
            Nat.mul_le_mul_left _ (by omega)
          exact add_le_add le_rfl (mul_le_mul' ((Nat.cast_le (α := ℝ≥0∞)).2 h2) (le_refl ((p : ℝ≥0∞)⁻¹)))
      _ = _ := by rw [E_add, E_const]
  | sign m k ih =>
    intro qh qs hW T Q
    obtain ⟨hpos, hW'⟩ := hW
    set X := g ^ x.val
    set Y := h ^ x.val
    set B : ℝ≥0∞ := (((qs - 1) * (T.length + qh + qs) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹
    set F := fin g h X Y (M := M) C hC
    -- the simulated value after reparametrization, as a function of `r` and `e`
    set S : ZMod p → ZMod p → ℝ≥0∞ := fun r e =>
      E ((k (g ^ r.val, h ^ r.val, r + e * x)).runSim g h X Y p C hC
        (match T.lookup ((g ^ r.val, h ^ r.val), m) with
          | some _ => T
          | none => (((g ^ r.val, h ^ r.val), m), e) :: T) (m :: Q)) F
    have hstep : ∀ r, (E (kwRO C hC T ((g ^ r.val, h ^ r.val), m)) fun eT =>
          E ((k (g ^ r.val, h ^ r.val, r + eT.1 * x)).runReal g h p C hC x eT.2 (m :: Q)) F) ≤
        (if (T.lookup ((g ^ r.val, h ^ r.val), m)).isSome then 1 else 0) +
          ((E (PMF.uniformOfFinset C hC) fun e => S r e) + B) := by
      intro r
      rcases hL : T.lookup ((g ^ r.val, h ^ r.val), m) with _ | e0
      · simp only [kwRO, hL, E_map, Function.comp_def, Option.isSome_none, Bool.false_eq_true,
          if_false, zero_add, S]
        rw [← E_const (PMF.uniformOfFinset C hC) B, ← E_add]
        refine E_mono _ fun e => (ih _ qh (qs - 1) (hW' _) _ (m :: Q)).trans ?_
        refine add_le_add le_rfl (le_of_eq ?_)
        simp only [B, List.length_cons]
        have : T.length + 1 + qh + (qs - 1) = T.length + qh + qs := by omega
        rw [this]
      · simp only [Option.isSome_some, if_true]
        refine le_trans ?_ le_self_add
        simp only [kwRO, hL, E_pure]
        exact E_le_one _ fun _ => PMF.coe_le_one _ _
    have hsim : (E (PMF.uniformOfFinset C hC) fun e => E (PMF.uniformOfFintype (ZMod p)) fun s =>
          E ((k (g ^ s.val * (X ^ e.val)⁻¹, h ^ s.val * (Y ^ e.val)⁻¹, s)).runSim g h X Y p C hC
            (match T.lookup ((g ^ s.val * (X ^ e.val)⁻¹, h ^ s.val * (Y ^ e.val)⁻¹), m) with
              | some _ => T
              | none => (((g ^ s.val * (X ^ e.val)⁻¹, h ^ s.val * (Y ^ e.val)⁻¹), m), e) :: T)
            (m :: Q)) F) =
        E (PMF.uniformOfFintype (ZMod p)) fun r => E (PMF.uniformOfFinset C hC) fun e => S r e := by
      refine (congrArg _ (funext fun e => ?_)).trans (E_comm _ _ _)
      rw [← E_uniform_add (e * x)]
      refine congrArg _ (funext fun r => ?_)
      have hg1 : g ^ p = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
      have hu : g ^ (r + e * x).val * (X ^ e.val)⁻¹ = g ^ r.val := by
        simp only [X]
        rw [pw_add g hg1, pw_mul g hg1, mul_comm x e, mul_inv_cancel_right]
      have hv : h ^ (r + e * x).val * (Y ^ e.val)⁻¹ = h ^ r.val := by
        simp only [Y]
        rw [pw_add h hh, pw_mul h hh, mul_comm x e, mul_inv_cancel_right]
      simp only [S, hu, hv]
    simp only [KWProg.runReal, KWProg.runSim, E_bind]
    have key : (T.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ + B ≤
        ((qs * (T.length + qh + qs) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
      simp only [B]
      rw [← add_mul]
      gcongr
      have : T.length + (qs - 1) * (T.length + qh + qs) ≤ qs * (T.length + qh + qs) := by
        rcases qs with _ | qs
        · omega
        · simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
      exact_mod_cast this
    calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun r =>
          (if (T.lookup ((g ^ r.val, h ^ r.val), m)).isSome then 1 else 0) +
            ((E (PMF.uniformOfFinset C hC) fun e => S r e) + B)) := E_mono _ hstep
      _ ≤ (T.length : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ +
            ((E (PMF.uniformOfFintype (ZMod p)) fun r => E (PMF.uniformOfFinset C hC) fun e => S r e)
              + B) := by
          rw [E_add, E_add, E_const]
          gcongr
          exact collide_le hg h T m
      _ ≤ _ := by
          rw [← hsim, add_left_comm]
          exact add_le_add le_rfl key

lemma main {g : G} [NeZero p] (hg : orderOf g = p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : KWForger G M p)
    (hA : ∀ h X Y, ∀ P ∈ (A h X Y).support, P.Within qH qS) :
    kwEUFAdv g p C hC A ≤
      ((PMF.uniformOfFintype (ZMod p)).bind fun x => (PMF.uniformOfFintype (ZMod p)).bind fun y =>
        kwSimGame g p C hC A (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)) true +
        (qS * (qH + qS) : ℝ≥0∞) / p := by
  have hδ : (qS * (qH + qS) : ℝ≥0∞) / p =
      ((qS * (([] : KWTable G M p).length + qH + qS) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    simp only [List.length_nil, zero_add]
    push_cast; rw [div_eq_mul_inv]
  have hg1 : g ^ p = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  rw [hδ]
  set c := ((qS * (([] : KWTable G M p).length + qH + qS) : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹
  unfold kwEUFAdv kwEUFGame kwSimGame
  rw [apply_eq_E, apply_eq_E]
  calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun x =>
        ((PMF.uniformOfFintype (ZMod p)).bind fun y =>
          (A (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)).bind fun P =>
            (P.runSim g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) p C hC [] []).bind fun out =>
              (kwRO C hC out.2.1 ((out.1.2.1, out.1.2.2.1), out.1.1)).map fun eT =>
                cpAccepts g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) out.1.2.1 out.1.2.2.1
                  eT.1 out.1.2.2.2 && !(out.2.2.contains out.1.1)) true + c) := by
        refine E_mono _ fun x => ?_
        rw [apply_eq_E, apply_eq_E]
        calc _ ≤ E (PMF.uniformOfFintype (ZMod p)) (fun y =>
              ((A (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)).bind fun P =>
                (P.runSim g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) p C hC [] []).bind
                  fun out =>
                  (kwRO C hC out.2.1 ((out.1.2.1, out.1.2.2.1), out.1.1)).map fun eT =>
                    cpAccepts g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) out.1.2.1
                      out.1.2.2.1 eT.1 out.1.2.2.2 && !(out.2.2.contains out.1.1)) true + c) := by
              refine E_mono _ fun y => ?_
              have hh : (g ^ y.val) ^ p = 1 := by
                rw [← pow_mul, mul_comm, pow_mul, hg1, one_pow]
              rw [apply_eq_E, apply_eq_E]
              calc _ ≤ E (A (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)) (fun P =>
                    E (P.runSim g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) p C hC [] [])
                      (fin g (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val) C hC) + c) := by
                    refine E_mono_supp _ fun P hP => ?_
                    rw [apply_eq_E]
                    exact coupling hg (g ^ y.val) hh C hC x P qH qS (hA _ _ _ P hP) [] []
                _ = _ := by rw [E_add, E_const]; rfl
          _ = _ := by rw [E_add, E_const]
    _ = _ := by rw [E_add, E_const]

end Coupling

end KWSimPf

open CityKW CryptologyCity

theorem solution {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M]
    (g : G) (p : ℕ) [NeZero p] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : KWForger G M p)
    (hA : ∀ h X Y, ∀ P ∈ (A h X Y).support, P.Within qH qS) :
    kwEUFAdv g p C hC A ≤
      ((PMF.uniformOfFintype (ZMod p)).bind fun x => (PMF.uniformOfFintype (ZMod p)).bind fun y =>
        kwSimGame g p C hC A (g ^ y.val) (g ^ x.val) ((g ^ y.val) ^ x.val)) true +
        (qS * (qH + qS) : ℝ≥0∞) / p :=
  KWSimPf.main hg.orderOf_eq C hC qH qS A hA

