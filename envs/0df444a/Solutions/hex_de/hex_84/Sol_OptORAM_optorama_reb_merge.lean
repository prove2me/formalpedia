-- Prove2me | solution 1 for OptORAM.optorama_reb_merge
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-12T18:26:06.473988+00:00
-- url     : https://prove2.me/submissions/0864adc8-b4ff-4aa9-bbdc-87a47f001f07

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge
import Definitions.hex_7c.hex_f2.Def_OptORAMReb
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
variable {σ : Type}
def lexec : List (LIns σ w) → σ → Mem w → σ × Mem w × List (LReq w)
  | [], s, m => (s, m, [])
  | .rd a u :: p, s, m =>
    let x := lexec p (u s (m (a s))) m
    (x.1, x.2.1, (false, a s, Word.zero w) :: x.2.2)
  | .wr a v u :: p, s, m =>
    let x := lexec p (u s) (Function.update m (a s) (v s))
    (x.1, x.2.1, (true, a s, v s) :: x.2.2)
  | .up u :: p, s, m => lexec p (u s) m
theorem arr_length (m : Mem w) (base len : ℕ) : (arr m base len).length = len := by
  simp [arr]
theorem arr_getElem (m : Mem w) (base len j : ℕ) (hj : j < (arr m base len).length) :
    (arr m base len)[j] = entAt m base j := by
  simp [arr]
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ}
theorem sA_eq (i : ℕ) : sA i = lA i + 3 * 2 ^ i := rfl
theorem lA_succ (i : ℕ) : lA (i + 1) = sA i + 3 * 2 ^ i := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  simp only [lA, sA, pow_succ]; omega
theorem lA_mono {i j : ℕ} (h : i ≤ j) : lA i ≤ lA j := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  simp only [lA]; omega
theorem sA_lt_lA_succ (i : ℕ) : sA i < lA (i + 1) := by
  have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [lA_succ]; omega
theorem sA_le_lA {i j : ℕ} (h : i < j) : sA i ≤ lA j :=
  le_trans (le_of_lt (sA_lt_lA_succ i)) (lA_mono h)
def AgreeL (m m' : Mem w) (n i : ℕ) : Prop :=
  ∀ j, i ≤ j → j < i + n → ∀ x, lA j ≤ x → x < sA j → m x = m' x
theorem arr_congr {m m' : Mem w} {base len : ℕ}
    (h : ∀ x, base ≤ x → x < base + 3 * len → m x = m' x) : arr m base len = arr m' base len := by
  simp only [arr]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  funext c
  simp only [entAt]
  apply h <;> have := c.isLt <;> omega
theorem AgreeL.tail {m m' : Mem w} {n i : ℕ} (h : AgreeL m m' (n + 1) i) : AgreeL m m' n (i + 1) :=
  fun j h1 h2 => h j (by omega) (by omega)
theorem AgreeL.level {m m' : Mem w} {n i : ℕ} (h : AgreeL m m' (n + 1) i) :
    arr m (lA i) (2 ^ i) = arr m' (lA i) (2 ^ i) :=
  arr_congr fun x h1 h2 => h i le_rfl (by omega) x h1 (by rw [sA_eq]; exact h2)
theorem viewL_congr {m m' : Mem w} : ∀ (n i c : ℕ), AgreeL m m' n i → viewL m n i c = viewL m' n i c
  | 0, _, _, _ => rfl
  | n + 1, i, c, h => by
    simp only [viewL, h.level, viewL_congr n (i + 1) (c / 2) h.tail]
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ} {σ : Type}
def seg (S : ℕ → Trace) : List (LIns σ w) → σ → Mem w → ℕ → Hist w
  | [], _, _, _ => []
  | .rd a u :: p, s, m, n0 => (m (a s), S n0) :: seg S p (u s (m (a s))) m (n0 + 1)
  | .wr a v u :: p, s, m, n0 =>
    (m (a s), S n0) :: seg S p (u s) (Function.update m (a s) (v s)) (n0 + 1)
  | .up u :: p, s, m, n0 => seg S p (u s) m n0
theorem aexec_seg (S : ℕ → Trace) : ∀ (p : List (LIns σ w)) (s : σ) (m : Mem w) (n0 : ℕ)
    (rest : List (Word w)),
    aexec p s ((seg S p s m n0).map Prod.fst ++ rest) = ((lexec p s m).1, (lexec p s m).2.2) := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons i p ih =>
    intro s m n0 rest
    cases i with
    | rd a u => simp only [seg, aexec, lexec, List.map_cons, List.cons_append, List.headD_cons,
        List.tail_cons, ih]
    | wr a v u => simp only [seg, aexec, lexec, List.map_cons, List.cons_append, List.tail_cons, ih]
    | up u => simp only [seg, aexec, lexec, ih]
theorem arr_succ (m : Mem w) (b n : ℕ) : arr m b (n + 1) = entAt m b 0 :: arr m (b + 3) n := by
  simp only [arr, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  funext c
  simp only [Function.comp_apply, entAt]
  congr 1; simp only [Nat.succ_eq_add_one]; ring
end Headline.Dict
end
section
set_option autoImplicit false
namespace Headline.GCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap
variable {w : ℕ}
theorem gcnt_lt (r : Regs w 1021) : gcnt r < 2 ^ w * 2 ^ w := by
  unfold gcnt
  have h1 := (r gHi).isLt
  have h2 := (r gLo).isLt
  calc (r gHi).val * 2 ^ w + (r gLo).val < (r gHi).val * 2 ^ w + 2 ^ w := by omega
    _ = ((r gHi).val + 1) * 2 ^ w := by ring
    _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h1
end Headline.GCall
end
section
set_option autoImplicit false
namespace Headline.CCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall
variable {w : ℕ}
theorem rd_setLx (r : Regs w 1021) (i : ℕ) : rd hC9 (setLx r i) = rd hC9 r := by
  funext j
  simp only [rd, setLx]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; have := j.isLt; simp [lxR, cR] at *; omega
theorem svMem_out (sb : ℕ) (r : Regs w 1021) (M : Mem w) (x : ℕ) (hx : x < sb ∨ sb + 990 ≤ x) :
    svMem sb r M 990 x = M x := by
  simp only [svMem]; rw [if_neg (by omega)]
theorem ph_setLx (r : Regs w 1021) (i : ℕ) : setLx r i phR = r phR := by
  simp only [setLx]; rw [Function.update_of_ne (by decide)]
end Headline.CCall
end
section
set_option autoImplicit false
namespace Headline.XLoop
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall
variable {w : ℕ}
theorem pc_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : pcOf (nxL r j s) = 0 := by
  simp only [nxL]; exact pc_setPc _ (Nat.two_pow_pos w)
theorem allSt_qX (a0 j : ℕ) (s : DS w) (h : Bd (2 ^ w - 1) s) :
    AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) (qX a0 j) s :=
  ⟨h, fun _ => h⟩
end Headline.XLoop
end
section
set_option autoImplicit false
namespace Headline.Flat
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop
variable {w : ℕ}
theorem bd_lt : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
theorem getDS_dctl (hw : 1 ≤ w) : ∀ (q : List (LIns (DS w) w)) (R : Regs w 1021) (hs : Hist w),
    AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) q (getDS R) →
      getDS (dctl q R hs) = (aexec q (getDS R) (hs.map Prod.fst)).1 := by
  intro q
  induction q with
  | nil => intros; rfl
  | cons i q ih =>
    intro R hs h
    have hh : (hs.map Prod.fst).headD (Word.zero w) = (hs.headD (Word.zero w, [])).1 := by
      cases hs <;> rfl
    have ht : (hs.map Prod.fst).tail = hs.tail.map Prod.fst := by
      cases hs <;> rfl
    cases i with
    | up u =>
      have e : getDS (setPc (setDS R (u (getDS R))) (pcOf R + 1)) = u (getDS R) := by
        rw [getDS_setPc, getDS_setDS']
        exact nrm_eq_of_bd bd_lt hw _ (allSt_head _ _ h.2)
      simp only [dctl, aexec]
      rw [ih _ _ (by rw [e]; exact h.2), e]
    | rd a u =>
      have e : getDS (dstepR R (u (getDS R) (hs.headD (Word.zero w, [])).1)
          (gcnt R + (hs.headD (Word.zero w, [])).2.length) (pcOf R + 1)) =
          u (getDS R) (hs.headD (Word.zero w, [])).1 := by
        rw [getDS_dstepR]; exact nrm_eq_of_bd bd_lt hw _ (allSt_head _ _ (h.2 _))
      simp only [dctl, aexec]
      rw [ih _ _ (by rw [e]; exact h.2 _), e, hh, ht]
    | wr a v u =>
      have e : getDS (dstepR R (u (getDS R))
          (gcnt R + (hs.headD (Word.zero w, [])).2.length) (pcOf R + 1)) = u (getDS R) := by
        rw [getDS_dstepR]; exact nrm_eq_of_bd bd_lt hw _ (allSt_head _ _ h.2)
      simp only [dctl, aexec]
      rw [ih _ _ (by rw [e]; exact h.2), e, ht]
end Headline.Flat
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
theorem renC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).MaxSample M := by
  intro g hg; simp only [renC, List.mem_map] at hg; obtain ⟨g', hg', rfl⟩ := hg; exact h g' hg'
end PerfORAM.Circ
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
section circ
open PerfORAM.EmbedR
theorem apply_frame {W : Type} (g : OblivCircuit.Gate W) (S : ℕ → Prop) (hS : ∀ i, ¬ S (g.addr i))
    (ρ : Fin g.m) (m m' : ℕ → W) (h : ∀ a, ¬ S a → m a = m' a) :
    (∀ a, ¬ S a → g.apply m ρ a = g.apply m' ρ a) ∧ ∀ a, S a → g.apply m ρ a = m a := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · unfold OblivCircuit.Gate.apply
    by_cases hex : ∃ i, g.addr i = a
    · simp only [dif_pos hex]
      have e : (fun i => m (g.addr i)) = fun i => m' (g.addr i) := funext fun i => h _ (hS i)
      rw [e]
    · simp only [dif_neg hex]; exact h a ha
  · unfold OblivCircuit.Gate.apply
    have hex : ¬ ∃ i, g.addr i = a := fun ⟨i, hi⟩ => hS i (hi ▸ ha)
    simp only [dif_neg hex]
theorem run_frame {W : Type} (S : ℕ → Prop) : ∀ (c : OblivCircuit.Circuit W), (∀ g ∈ c, ∀ i, ¬ S (g.addr i)) →
    ∀ (t : OblivCircuit.Circuit.Tape c) (m m' : ℕ → W), (∀ a, ¬ S a → m a = m' a) →
      (∀ a, ¬ S a → OblivCircuit.Circuit.run c t m a = OblivCircuit.Circuit.run c t m' a) ∧
        ∀ a, S a → OblivCircuit.Circuit.run c t m a = m a
  | [], _, _, _, _, h => ⟨h, fun _ _ => rfl⟩
  | g :: c, hc, t, m, m', h => by
    have hg := apply_frame g S (hc g (by simp)) t.1 m m' h
    have ih := run_frame S c (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')) t.2 _ _ hg.1
    refine ⟨ih.1, fun a ha => ?_⟩
    show OblivCircuit.Circuit.run c t.2 (g.apply m t.1) a = m a
    rw [ih.2 a ha, hg.2 a ha]
end circ
end Headline.PRun
end
section
set_option autoImplicit false
namespace Headline.DView
open OblivRAM OblivRAMLib OblivRAMLib.Machine OblivHT OblivHT2 CombX.Wrap CombX.CallGe Headline.Regmap Headline.GCall Headline.Dict Headline.CCall Headline.Seg Headline.Access Headline.DOp Headline.DOpP
variable {w : ℕ}
theorem mem_tgE {m : ℕ} (t : ℕ) (S : Fin m → Elem w) (e : Ent w) :
    e ∈ tgE t S ↔ ∃ p k v, S p = some (k, v) ∧ e = tagE t k v := by
  simp only [tgE, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨p, hp⟩
    cases h : S p with
    | none => rw [h] at hp; cases hp
    | some kv => rw [h] at hp; cases hp; exact ⟨p, kv.1, kv.2, h, rfl⟩
  · rintro ⟨p, k, v, h, rfl⟩; exact ⟨p, by rw [h]; rfl⟩
theorem val_ofNat {t : ℕ} (h : t < 2 ^ w) : (Word.ofNat w t).val = t := by
  simp only [Word.ofNat]; exact Nat.mod_eq_of_lt h
theorem stampE_0 (e : Ent w) : stampE e 0 = e 0 := by unfold stampE; split_ifs <;> rfl
theorem key_stampE (e : Ent w) : key (stampE e) = key e := by unfold key; rw [stampE_0]
theorem mkS_tagE (s : ℕ → Bool) {t : ℕ} (k v : Word w) (ht : t / 4 % 2 = 0) (h4 : t + 4 < 2 ^ w) :
    mkS s (tagE t k v) = tagE (t + 4 * (s k.val).toNat) k v := by
  unfold mkS
  have hk : key (tagE t k v) = k.val := rfl
  rw [hk]
  cases hs : s k.val
  · simp
  · simp only [if_true, Bool.toNat_true]
    unfold stampE
    have h1 : ((tagE t k v) 1).val = t := val_ofNat (by omega)
    rw [h1, if_neg (by omega)]
    rfl
theorem lvM_false {m₁ m₂ : ℕ} (i : ℕ) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    lvM i (fun _ => false) S₁ S₂ = lvE i S₁ S₂ := by
  have e : mkS (w := w) (fun _ => false) = id := by funext e; simp [mkS]
  unfold lvM; rw [e, List.map_id]
theorem mem_lvM {m₁ m₂ : ℕ} {i : ℕ} (hi : 8 * i + 8 ≤ 2 ^ w) (s : ℕ → Bool) (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) (e : Ent w) :
    e ∈ lvM i s S₁ S₂ ↔
      (∃ p k v, S₁ p = some (k, v) ∧ e = tagE (8 * i + 1 + 4 * (s k.val).toNat) k v) ∨
      (∃ p k v, S₂ p = some (k, v) ∧ e = tagE (8 * i + 2 + 4 * (s k.val).toNat) k v) := by
  unfold lvM
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases List.mem_append.1 hx with h1 | h2
    · obtain ⟨p, k, v, hp, rfl⟩ := (mem_tgE _ _ _).1 h1
      exact Or.inl ⟨p, k, v, hp, mkS_tagE s k v (by omega) (by omega)⟩
    · obtain ⟨p, k, v, hp, rfl⟩ := (mem_tgE _ _ _).1 h2
      exact Or.inr ⟨p, k, v, hp, mkS_tagE s k v (by omega) (by omega)⟩
  · rintro (⟨p, k, v, hp, rfl⟩ | ⟨p, k, v, hp, rfl⟩)
    · exact ⟨tagE (8 * i + 1) k v, List.mem_append_left _ ((mem_tgE _ _ _).2 ⟨p, k, v, hp, rfl⟩),
        mkS_tagE s k v (by omega) (by omega)⟩
    · exact ⟨tagE (8 * i + 2) k v, List.mem_append_right _ ((mem_tgE _ _ _).2 ⟨p, k, v, hp, rfl⟩),
        mkS_tagE s k v (by omega) (by omega)⟩
def KeyFun {m : ℕ} (S : Fin m → Elem w) : Prop :=
  ∀ p q (k v v' : Word w), S p = some (k, v) → S q = some (k, v') → v = v'
theorem findKey_isSome {m : ℕ} (S : Fin m → Elem w) (k : Word w) :
    (findKey S k).isSome = true ↔ ∃ p v, S p = some (k, v) := by
  unfold findKey
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]; exact h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact h
theorem ls_tag {m₁ m₂ : ℕ} {L : ℕ} {live : ℕ → Bool}
    {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)} {σ : ℕ → ℕ → Bool} (hL : 8 * L ≤ 2 ^ w)
    {e : Ent w} (h : LS L live St σ e) :
    ∃ i < L, live i = true ∧ tagLev (e 1) = i ∧ (e 1).val < 8 * L ∧
      ((tagSt (e 1) = 1 ∧ (e 1).val = 8 * i + 1 + 4 * (σ i (key e)).toNat ∧
          ∃ p, (St i).1 p = some (e 0, e 2)) ∨
        (tagSt (e 1) = 2 ∧ (e 1).val = 8 * i + 2 + 4 * (σ i (key e)).toNat ∧
          ∃ p, (St i).2 p = some (e 0, e 2))) := by
  obtain ⟨i, hi, hl, he⟩ := h
  refine ⟨i, hi, hl, ?_⟩
  rcases (mem_lvM (by omega) _ _ _ e).1 he with ⟨p, k, v, hp, rfl⟩ | ⟨p, k, v, hp, rfl⟩
  · have hb := Bool.toNat_le (σ i k.val)
    have hv : (tagE (8 * i + 1 + 4 * (σ i k.val).toNat) k v 1).val = 8 * i + 1 + 4 * (σ i k.val).toNat :=
      val_ofNat (by omega)
    refine ⟨?_, by rw [hv]; omega, Or.inl ⟨?_, by rw [hv]; rfl, p, hp⟩⟩
    · unfold tagLev; rw [hv]; omega
    · unfold tagSt; rw [hv]; omega
  · have hb := Bool.toNat_le (σ i k.val)
    have hv : (tagE (8 * i + 2 + 4 * (σ i k.val).toNat) k v 1).val = 8 * i + 2 + 4 * (σ i k.val).toNat :=
      val_ofNat (by omega)
    refine ⟨?_, by rw [hv]; omega, Or.inr ⟨?_, by rw [hv]; rfl, p, hp⟩⟩
    · unfold tagLev; rw [hv]; omega
    · unfold tagSt; rw [hv]; omega
theorem key_of_find {l : List (Ent w)} {k : ℕ} {e : Ent w} (h : l.find? (fk k) = some e) :
    key e = k := by
  have := List.find?_some h
  simpa [fk] using this
theorem find_isSome_of_mem {l : List (Ent w)} {k : ℕ} {e : Ent w} (he : e ∈ l) (hk : key e = k) :
    ∃ e', l.find? (fk k) = some e' := by
  cases h : l.find? (fk k) with
  | some e' => exact ⟨e', rfl⟩
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp [fk, hk]) (h e he)
end Headline.DView
end
section
set_option autoImplicit false
namespace Headline.Contr
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.Access Headline.Rebuild Headline.DView
variable {w : ℕ}
theorem mem_filter_real {e : Ent w} {B : List (Ent w)} (he : key e < 2 ^ w - 1) :
    e ∈ B.filter realE ↔ e ∈ B := by
  simp [List.mem_filter, realE, he]
end Headline.Contr
end
section
namespace OptCompactLib
open OblivCircuit
section Basic
variable {W : Type}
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
section GateOf
variable {W : Type} [Inhabited W]
def restrictL (L : List ℕ) (mem : ℕ → W) : ℕ → W := fun a => if a ∈ L then mem a else default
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
theorem runD_opC_of_reads (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W))
    (hG : ∀ mem x, x ∈ L → G (restrictL L mem) x = G mem x) (mem : ℕ → W) :
    runD (opC L hL G) mem = fun x => if x ∈ L then G mem x else mem x := by
  rw [runD_opC]; funext x; split_ifs with h
  · exact hG mem x h
  · rfl
theorem cswapG_reads (L ctrl : List ℕ) (P : List W → Bool) (a b : ℕ)
    (hc : ∀ c ∈ ctrl, c ∈ L) (ha : a ∈ L) (hb : b ∈ L) (mem : ℕ → W) (x : ℕ) (hx : x ∈ L) :
    cswapG ctrl P a b (restrictL L mem) x = cswapG ctrl P a b mem x := by
  have hmap : ctrl.map (restrictL L mem) = ctrl.map mem := by
    apply List.map_congr_left; intro c hcm; simp [restrictL, hc c hcm]
  unfold cswapG; rw [hmap]
  simp only [restrictL, ha, hb, hx, if_true]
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
section
namespace OptCompactLib
open OblivCircuit
section Layout
variable {W : Type}
def lay {s : ℕ} (hs : 0 < s) (M : ℕ → Fin s → W) : ℕ → W := fun a => M (a / s) ⟨a % s, Nat.mod_lt _ hs⟩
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
end Layout
section Swap
variable {W : Type}
theorem divmod_rec {s : ℕ} (hs : 0 < s) (r : ℕ) (j : Fin s) :
    (s * r + j) / s = r ∧ (s * r + j) % s = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j.2]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
def swapCells (a b : ℕ) (mem : ℕ → W) : ℕ → W := fun x =>
  if x = a then mem b else if x = b then mem a else mem x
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
section RecSwap
variable {w : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_wordSwapC_le (s i k : ℕ) (P : Word w → Word w → Bool) (j : ℕ) :
    Circuit.cost (wordSwapC (w := w) s i k P j) ≤ 4 := by
  unfold wordSwapC; split_ifs
  · unfold cswapC; rw [cost_opC]; unfold cellsJ; split_ifs <;> simp
  · simp [cost_nil]
theorem cost_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.cost (recSwapC (w := w) s i k P) ≤ 4 * s := by
  unfold recSwapC
  have := cost_seqC_le ((List.finRange s).reverse.map (fun j : Fin s => wordSwapC (w := w) s i k P j.val)) 4 (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
    exact cost_wordSwapC_le s i k P j)
  rw [List.length_map, List.length_reverse, List.length_finRange] at this; linarith
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.Deterministic (recSwapC (w := w) s i k P) := by
  unfold recSwapC; apply det_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · exact det_opC _ _ _
  · exact det_nil
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_recSwapC (s i k : ℕ) (P : Word w → Word w → Bool) :
    Circuit.MaxArity (recSwapC (w := w) s i k P) 4 := by
  unfold recSwapC; apply arity_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨j, -, rfl⟩ := hc
  unfold wordSwapC; split_ifs
  · apply arity_opC; unfold cellsJ; split_ifs <;> simp
  · exact arity_nil _
attribute [local instance] OptCompactLib.instInhabitedWord in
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
section
namespace OptCompactLib
open OblivCircuit OptCompact
section SortNet
variable {w s n : ℕ}
def recAct (hs : 0 < s) (key : Word w → ℕ) (c : Comparator n) (y : Fin n → Rec w s) :
    Fin n → Rec w s :=
  if key (header hs (y c.j)) < key (header hs (y c.i)) then y ∘ Equiv.swap c.i c.j else y
def tauOf (c : Comparator n) (k : Fin n → ℕ) : Equiv.Perm (Fin n) :=
  if k c.j < k c.i then Equiv.swap c.i c.j else 1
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
end OptCompactLib
end
section
namespace OptShuffleAux
open OblivCircuit
variable {W : Type}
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
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
instance tape_nonempty {W : Type} : (c : Circuit W) → Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => by
      haveI := tape_nonempty c
      haveI : Nonempty (Fin g.m) := ⟨⟨0, g.m_pos⟩⟩
      exact inferInstanceAs (Nonempty (Fin g.m × Circuit.Tape c))
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
variable {W : Type}
theorem shiftC_cost (c : Circuit W) (d : ℕ) : (shiftC c d).cost = c.cost := by
  simp [shiftC, Circuit.cost, Function.comp_def, shiftGate]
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
end OptShuffleAux
end
section
namespace OblivRAMLib.CExt
open OblivCircuit OptCompact OptCompactLib
section Pass
variable {W : Type} [Inhabited W]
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
end SortSec
end OblivRAMLib.CExt
end
section
namespace PerfORAM
open OblivCircuit Circ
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
end PerfORAM
end
section
namespace PerfORAM
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
variable {w : ℕ}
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
attribute [local instance] OptCompactLib.instInhabitedWord in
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
section
set_option autoImplicit false
namespace OblivRAMLib.CkPos
open OblivCircuit OptCompact OptCompactLib OblivRAMLib.CExt
def PosAr {W : Type} (c : Circuit W) : Prop := ∀ g ∈ c, 1 ≤ g.k
variable {W : Type}
theorem length_le_cost : ∀ c : Circuit W, PosAr c → c.length ≤ c.cost
  | [], _ => by simp
  | g :: c, h => by
    have h1 := h g (by simp)
    have h2 := length_le_cost c (fun g' hg' => h g' (by simp [hg']))
    simp only [List.length_cons, Circuit.cost, List.map_cons, List.sum_cons] at h2 ⊢
    omega
theorem pos_append {c₁ c₂ : Circuit W} (h₁ : PosAr c₁) (h₂ : PosAr c₂) : PosAr (c₁ ++ c₂) := by
  intro g hg; rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h
theorem pos_nil : PosAr ([] : Circuit W) := fun g hg => by simp at hg
theorem pos_seqC (cs : List (Circuit W)) (h : ∀ c ∈ cs, PosAr c) : PosAr (seqC cs) := by
  intro g hg
  simp only [seqC, List.mem_flatten] at hg
  obtain ⟨c, hc, hg⟩ := hg
  exact h c hc g hg
theorem pos_opC [Inhabited W] (L : List ℕ) (hL : L.Nodup) (G : (ℕ → W) → (ℕ → W)) (hne : L ≠ []) :
    PosAr (opC L hL G) := by
  intro g hg; simp [opC] at hg; subst hg
  simp only [gateOf]; exact List.length_pos_of_ne_nil hne
theorem pos_cellC [Inhabited W] (g : CG W) : PosAr (cellC g) := by
  unfold cellC; apply pos_opC
  intro h; have : g.t ∈ (g.t :: g.src).dedup := List.mem_dedup.2 (by simp)
  rw [h] at this; simp at this
theorem pos_passC [Inhabited W] (gs : List (CG W)) : PosAr (passC gs) := by
  unfold passC; apply pos_seqC; intro c hc
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hc; exact pos_cellC g
theorem pos_shiftC (d : ℕ) (c : Circuit W) (h : PosAr c) : PosAr (OptShuffleAux.shiftC c d) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact h g' hg'
variable {w : ℕ}
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_netC (s : ℕ) (key : Word w → ℕ) {n : ℕ} (cs : List (Comparator n)) :
    PosAr (netC (w := w) s key cs) := by
  unfold netC; apply pos_seqC; intro c hc
  simp only [List.mem_map] at hc; obtain ⟨c, -, rfl⟩ := hc
  unfold compC recSwapC; apply pos_seqC; intro c' hc'
  simp only [List.mem_map] at hc'; obtain ⟨j, -, rfl⟩ := hc'
  unfold wordSwapC; split_ifs
  · unfold cswapC; apply pos_opC; unfold cellsJ; split_ifs <;> simp
  · exact pos_nil
end OblivRAMLib.CkPos
end
section
set_option autoImplicit false
namespace Headline.CircC
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
def bpass : List (Ent w) → List (Ent w)
  | [] => []
  | x :: xs => match bpass xs with
    | [] => [x]
    | y :: ys => if sw x y then y :: x :: ys else x :: y :: ys
theorem bpass_perm : ∀ l : List (Ent w), (bpass l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => by
    have ih := bpass_perm xs
    simp only [bpass]
    split
    · rename_i h; rw [h] at ih; rw [List.Perm.eq_nil ih.symm]
    · rename_i y ys h
      rw [h] at ih
      split
      · exact (List.Perm.swap x y ys).trans (ih.cons x)
      · exact ih.cons x
theorem bpass_sorted : ∀ l : List (Ent w), Dict.Sorted l → Dict.Sorted (bpass l)
  | [] => fun _ => List.Pairwise.nil
  | x :: xs => fun hs => by
    unfold Dict.Sorted at hs ⊢
    rw [List.pairwise_cons] at hs
    have ih := bpass_sorted xs hs.2
    have hp := bpass_perm xs
    unfold Dict.Sorted at ih
    simp only [bpass]
    split
    · exact List.pairwise_singleton _ _
    · rename_i y ys h
      rw [h] at ih hp
      have hx : ∀ z ∈ y :: ys, key x ≤ key z := fun z hz => hs.1 z (hp.subset hz)
      split
      · rename_i hsw
        simp only [sw, decide_eq_true_eq] at hsw
        rw [List.pairwise_cons] at ih ⊢
        refine ⟨fun z hz => ?_, List.pairwise_cons.2 ⟨fun z hz => hx z (List.mem_cons_of_mem _ hz), ih.2⟩⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact le_of_eq hsw.1.symm
        · exact ih.1 z hz
      · exact List.pairwise_cons.2 ⟨hx, ih⟩
theorem bpass_first : ∀ l : List (Ent w), Dict.Sorted l → ∀ (k : ℕ) (e : Ent w),
    (bpass l).find? (fk k) = some e → ∀ e' ∈ l, key e' = k → tg e ≤ tg e'
  | [] => fun _ k e h => by simp [bpass] at h
  | x :: xs => fun hs k e hf e' he' hk => by
    have hs' := hs
    unfold Dict.Sorted at hs
    rw [List.pairwise_cons] at hs
    have ih := bpass_first xs hs.2
    have hp := bpass_perm xs
    have hso := bpass_sorted xs hs.2
    simp only [bpass] at hf
    split at hf
    · rename_i h
      rw [h] at hp
      have hxs : xs = [] := List.Perm.eq_nil hp.symm
      subst hxs
      rw [List.find?_cons] at hf
      have he : e' = x := by simpa using he'
      subst he
      split at hf
      · cases hf; exact le_rfl
      · simp at hf
    · rename_i y ys h
      rw [h] at hp hso ih
      unfold Dict.Sorted at hso
      rw [List.pairwise_cons] at hso
      have hyx : ∀ z ∈ xs, key z = key x → key y = key x := by
        intro z hz hzk
        have h1 : key x ≤ key y := hs.1 y (hp.subset List.mem_cons_self)
        rcases List.mem_cons.1 (hp.symm.subset hz) with rfl | hz'
        · exact hzk
        · have := hso.1 z hz'; omega
      split at hf
      · rename_i hsw
        simp only [sw, decide_eq_true_eq] at hsw
        rw [List.find?_cons] at hf
        by_cases hky : key y = k
        · have : fk k y = true := by simp [fk, hky]
          rw [this] at hf; cases hf
          rcases List.mem_cons.1 he' with rfl | he'
          · exact le_of_lt hsw.2
          · exact ih k e (by rw [List.find?_cons, this]) e' he' hk
        · have h1 : fk k y = false := by simp [fk, hky]
          have h2 : fk k x = false := by simp [fk]; omega
          rw [h1, List.find?_cons, h2] at hf
          rcases List.mem_cons.1 he' with rfl | he'
          · simp [fk] at h2; exact absurd hk h2
          · exact ih k e (by rw [List.find?_cons, h1]; exact hf) e' he' hk
      · rename_i hsw
        simp only [sw, decide_eq_true_eq, not_and, not_lt] at hsw
        rw [List.find?_cons] at hf
        by_cases hkx : key x = k
        · have : fk k x = true := by simp [fk, hkx]
          rw [this] at hf; cases hf
          rcases List.mem_cons.1 he' with rfl | he'
          · exact le_rfl
          · have hy := hyx e' he' (hk.trans hkx.symm)
            have hfy : (y :: ys).find? (fk k) = some y := by
              rw [List.find?_cons]; simp [fk, hy, hkx]
            exact (hsw hy.symm).trans (ih k y hfy e' he' hk)
        · have h2 : fk k x = false := by simp [fk, hkx]
          rw [h2] at hf
          rcases List.mem_cons.1 he' with rfl | he'
          · exact absurd hk hkx
          · exact ih k e hf e' he' hk
open OblivCircuit OptCompactLib
theorem mem_six {d x : ℕ} : x ∈ six d ↔ d ≤ x ∧ x < d + 6 := by
  simp only [six, List.mem_cons, List.mem_nil_iff, or_false]; omega
theorem cxG_out (d : ℕ) (mem : Mem w) (x : ℕ) (hx : x < d ∨ d + 6 ≤ x) : cxG d mem x = mem x := by
  unfold cxG
  split_ifs with h1
  · beta_reduce; rw [if_neg (by omega), if_neg (by omega)]
  · rfl
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem entAt_restr (d : ℕ) (mem : Mem w) (j : ℕ) (hj : j < 2) :
    entAt (restrictL (six d) mem) d j = entAt mem d j := by
  funext c
  simp only [entAt, restrictL]
  rw [if_pos (mem_six.2 (by have := c.2; omega))]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cxG_reads (d : ℕ) (mem : Mem w) (x : ℕ) (hx : x ∈ six d) :
    cxG d (restrictL (six d) mem) x = cxG d mem x := by
  have hx' := mem_six.1 hx
  unfold cxG
  rw [entAt_restr d mem 0 (by norm_num), entAt_restr d mem 1 (by norm_num)]
  split_ifs with h1
  · beta_reduce; simp only [restrictL, mem_six]; split_ifs <;> first | rfl | omega
  · simp only [restrictL, mem_six]; rw [if_pos hx']
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem runD_cxC (d : ℕ) (mem : Mem w) : runD (cxC d) mem = cxG d mem := by
  unfold cxC
  rw [runD_opC_of_reads _ _ _ (fun m x hx => cxG_reads d m x hx)]
  funext x; split_ifs with h
  · rfl
  · exact (cxG_out d mem x (by rw [mem_six] at h; omega)).symm
theorem entAt_cxG0 (d : ℕ) (mem : Mem w) :
    entAt (cxG d mem) d 0 = if sw (entAt mem d 0) (entAt mem d 1) then entAt mem d 1 else entAt mem d 0 := by
  unfold cxG
  split_ifs with h
  · funext c; simp only [entAt]; rw [if_pos (by have := c.2; omega)]; congr 1; omega
  · rfl
theorem entAt_cxG1 (d : ℕ) (mem : Mem w) :
    entAt (cxG d mem) (d + 3) 0 =
      if sw (entAt mem d 0) (entAt mem d 1) then entAt mem d 0 else entAt mem d 1 := by
  unfold cxG
  split_ifs with h
  · funext c; simp only [entAt]; rw [if_neg (by omega), if_pos (by have := c.2; omega)]; congr 1; omega
  · funext c; simp only [entAt]
theorem bpC_spec : ∀ (n d : ℕ) (mem : Mem w),
    (∀ x, x < d ∨ d + 3 * n ≤ x → runD (bpC d n) mem x = mem x) ∧
      arr (runD (bpC d n) mem) d n = bpass (arr mem d n)
  | 0, d, mem => ⟨fun _ _ => rfl, rfl⟩
  | 1, d, mem => ⟨fun _ _ => rfl, by simp [bpC, runD, arr, bpass]⟩
  | n + 2, d, mem => by
    obtain ⟨hf, ha⟩ := bpC_spec (n + 1) (d + 3) mem
    set m1 := runD (bpC (d + 3) (n + 1)) mem
    have hrun : runD (bpC d (n + 2)) mem = cxG d m1 := by
      simp only [bpC]; rw [runD_append, runD_cxC]
    rw [hrun]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [cxG_out d m1 x (by omega), hf x (by omega)]
    · have hx0 : entAt m1 d 0 = entAt mem d 0 := by
        funext c; simp only [entAt]; exact hf _ (by omega)
      have hy : entAt m1 d 1 = entAt m1 (d + 3) 0 := by funext c; simp only [entAt]
      rw [arr_succ, arr_succ mem, bpass, ← ha, arr_succ m1, arr_succ (cxG d m1)]
      have hrest : arr (cxG d m1) (d + 3 + 3) n = arr m1 (d + 3 + 3) n := by
        simp only [arr]; apply List.map_congr_left; intro j _; funext c
        simp only [entAt]; exact cxG_out d m1 _ (by omega)
      rw [hrest, entAt_cxG0, entAt_cxG1, hx0, ← hy]
      simp only [hy]
      split_ifs <;> rfl
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).Deterministic
  | 0, _ => det_nil
  | 1, _ => det_nil
  | n + 2, d => det_append (det_bpC (n + 1) (d + 3)) (det_opC _ _ _)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).MaxArity 6
  | 0, _ => arity_nil 6
  | 1, _ => arity_nil 6
  | n + 2, d => arity_append (arity_bpC (n + 1) (d + 3)) (arity_opC _ _ _ (by simp [six]))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_bpC : ∀ (n d : ℕ), (bpC (w := w) d n).cost ≤ 6 * n
  | 0, _ => le_of_eq rfl
  | 1, _ => by simp [bpC, cost_nil]
  | n + 2, d => by
    simp only [bpC]; rw [cost_append, cxC, cost_opC]
    have := cost_bpC (n + 1) (d + 3); simp [six]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_bpC : ∀ (n d : ℕ), ∀ g ∈ bpC (w := w) d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [bpC] at hg
  | 1, _ => fun g hg => by simp [bpC] at hg
  | n + 2, d => fun g hg i => by
    simp only [bpC, List.mem_append] at hg
    rcases hg with hg | hg
    · have := addr_bpC (n + 1) (d + 3) g hg i; omega
    · simp only [cxC, opC, List.mem_singleton] at hg; subst hg
      have := mem_six.1 (List.get_mem (six d) i)
      simp only [gateOf]; omega
theorem dumW_val : (dumW (w := w)).val = 2 ^ w - 1 :=
  val_ofNat (by have := Nat.two_pow_pos w; omega)
def srec (b T : ℕ) (mem : Mem w) (p : ℕ) : Ent w :=
  ![if mem (b + 3 * p) = Word.ofNat w 1 then mem (b + 3 * p + 1) else dumW, Word.ofNat w T,
    mem (b + 3 * p + 2)]
theorem srec_shift (b T m q : ℕ) (mem : Mem w) : srec b T mem (m + q) = srec (b + 3 * m) T mem q := by
  unfold srec; rw [show b + 3 * (m + q) = b + 3 * m + 3 * q by ring]
theorem cpG_t (d2 n2 sc t m₁ src a : ℕ) : (cpG (w := w) d2 n2 sc t m₁ src a).t = src + a := by
  unfold cpG; split_ifs <;> rfl
theorem cpG_src (d2 n2 sc t m₁ m₂ src a : ℕ) (ha : a < 3 * (n2 + m₁ + m₂)) :
    ∀ x ∈ (cpG (w := w) d2 n2 sc t m₁ src a).src,
      (d2 ≤ x ∧ x < d2 + 3 * n2) ∨ (sc ≤ x ∧ x < sc + 3 * (m₁ + m₂)) := by
  intro x hx
  unfold cpG at hx
  split_ifs at hx with h1 h2 h3 <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx <;> omega
theorem cpG_len (d2 n2 sc t m₁ src a : ℕ) : (cpG (w := w) d2 n2 sc t m₁ src a).src.length ≤ 2 := by
  unfold cpG; split_ifs <;> simp
theorem cpG_val (d2 n2 sc t m₁ src a : ℕ) (mem : Mem w) :
    (cpG (w := w) d2 n2 sc t m₁ src a).φ (mem (src + a)) ((cpG (w := w) d2 n2 sc t m₁ src a).src.map mem) =
      if a / 3 < n2 then mem (d2 + a)
      else srec sc (stTag t m₁ (a / 3 - n2)) mem (a / 3 - n2) ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ := by
  unfold cpG
  split_ifs with h1 h2 h3
  · rfl
  · have : (⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 := Fin.ext h2
    rw [this]; simp [srec]
  · have : (⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 1 := Fin.ext h3
    rw [this]; simp [srec]
  · have : (⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 := Fin.ext (by simp; omega)
    rw [this]; simp [srec]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cpC_spec (d2 n2 sc t m₁ m₂ src : ℕ) (mem : Mem w)
    (h1 : d2 + 3 * n2 ≤ src ∨ src + 3 * (n2 + m₁ + m₂) ≤ d2)
    (h2 : sc + 3 * (m₁ + m₂) ≤ src ∨ src + 3 * (n2 + m₁ + m₂) ≤ sc) :
    (∀ x, x < src ∨ src + 3 * (n2 + m₁ + m₂) ≤ x → runD (cpC d2 n2 sc t m₁ m₂ src) mem x = mem x) ∧
      arr (runD (cpC d2 n2 sc t m₁ m₂ src) mem) src (n2 + m₁ + m₂) =
        arr mem d2 n2 ++ (List.range (m₁ + m₂)).map (fun p => srec sc (stTag t m₁ p) mem p) := by
  set gs := (List.range (3 * (n2 + m₁ + m₂))).map (cpG (w := w) d2 n2 sc t m₁ src)
  have hts : gs.map CExt.CG.t = (List.range (3 * (n2 + m₁ + m₂))).map (src + ·) := by
    simp only [gs, List.map_map]; apply List.map_congr_left; intro a _; exact cpG_t _ _ _ _ _ _ _
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    rw [cpG_t] at hm
    have := cpG_src d2 n2 sc t m₁ m₂ src b hb _ hm
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  have hval : ∀ a < 3 * (n2 + m₁ + m₂), runD (CExt.passC gs) mem (src + a) =
      if a / 3 < n2 then mem (d2 + a)
      else srec sc (stTag t m₁ (a / 3 - n2)) mem (a / 3 - n2) ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ := by
    intro a ha
    have := hv (cpG d2 n2 sc t m₁ src a) (List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩)
    rw [cpG_t] at this; rw [this, cpG_val]
  refine ⟨fun x hx => hf x ?_, ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · show arr (runD (CExt.passC gs) mem) src (n2 + m₁ + m₂) = _
    rw [arr, show List.range (n2 + m₁ + m₂) = List.range (n2 + (m₁ + m₂)) by rw [Nat.add_assoc],
      List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
      funext c
      simp only [entAt]
      have hc := c.2
      rw [show src + 3 * j + ↑c = src + (3 * j + ↑c) by ring, hval (3 * j + c) (by omega), if_pos (by omega)]
      congr 1; omega
    · apply List.map_congr_left; intro p hp; rw [List.mem_range] at hp
      funext c
      simp only [Function.comp_apply, entAt]
      have hc := c.2
      rw [show src + 3 * (n2 + p) + ↑c = src + (3 * (n2 + p) + ↑c) by ring, hval (3 * (n2 + p) + c) (by omega),
        if_neg (by omega)]
      have e1 : (3 * (n2 + p) + c) / 3 - n2 = p := by omega
      have e2 : (⟨(3 * (n2 + p) + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
      simp only [e1, e2]
theorem srec_cases (b T : ℕ) (mem : Mem w) (p : ℕ) :
    (decElem (fun j : Fin 3 => mem (b + 3 * p + j)) = none ∧ realE (srec b T mem p) = false) ∨
      ∃ k v, decElem (fun j : Fin 3 => mem (b + 3 * p + j)) = some (k, v) ∧
        srec b T mem p = DView.tagE T k v := by
  unfold decElem
  by_cases h : mem (b + 3 * p + ((0 : Fin 3) : ℕ)) = Word.ofNat w 1
  · right
    refine ⟨_, _, if_pos h, ?_⟩
    have h' : mem (b + 3 * p) = Word.ofNat w 1 := by simpa using h
    funext c; fin_cases c <;> simp [srec, DView.tagE, h']
  · left
    refine ⟨if_neg h, ?_⟩
    have h' : ¬ mem (b + 3 * p) = Word.ofNat w 1 := by simpa using h
    simp [srec, realE, key, h', dumW_val]
theorem filt_tg {m : ℕ} (b T : ℕ) (mem : Mem w) (g : ℕ → Ent w) (hg : ∀ p < m, g p = srec b T mem p)
    (l : List (Fin m)) :
    ((l.map fun p => g p.val).filter realE) =
      (l.filterMap fun p => ((readArrAt b m mem) p).map fun kv => DView.tagE T kv.1 kv.2).filter realE := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.filterMap_cons, hg p p.2]
    rcases srec_cases b T mem p with ⟨h1, h2⟩ | ⟨k, v, h1, h2⟩
    · have : readArrAt b m mem p = none := h1
      rw [this, List.filter_cons, h2]; simpa using ih
    · have : readArrAt b m mem p = some (k, v) := h1
      rw [this, h2]; simp only [Option.map_some]
      rw [List.filter_cons, List.filter_cons, ih]
theorem sr_filter (sc t m₁ m₂ : ℕ) (mem : Mem w) :
    ((List.range (m₁ + m₂)).map (fun p => srec sc (stTag t m₁ p) mem p)).filter realE =
      (lvE t (readArrAt sc m₁ mem) (readArrAt (sc + 3 * m₁) m₂ mem)).filter realE := by
  rw [List.range_add, List.map_append, List.map_map, lvE, List.filter_append, List.filter_append]
  unfold tgE
  congr 1
  · rw [← List.map_coe_finRange_eq_range, List.map_map]
    exact filt_tg sc (8 * t + 1) mem (fun p => srec sc (stTag t m₁ p) mem p)
      (fun p hp => by simp [stTag, hp]) _
  · rw [← List.map_coe_finRange_eq_range, List.map_map]
    refine filt_tg (sc + 3 * m₁) (8 * t + 2) mem (fun q => srec sc (stTag t m₁ (m₁ + q)) mem (m₁ + q))
      (fun q _ => by rw [srec_shift]; simp [stTag]) _
theorem arr_writeRecs (mem : Mem w) (d n : ℕ) (y : Fin n → OblivCircuit.Rec w 3) :
    arr (PerfORAM.writeRecs mem d y) d n = List.ofFn y := by
  rw [List.ofFn_eq_map, arr, ← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left; intro i _
  funext c
  simp only [Function.comp_apply, entAt, PerfORAM.writeRecs]
  have hc := c.2; have hi := i.2
  rw [dif_pos ⟨by omega, by omega⟩]
  have e1 : (d + 3 * ↑i + ↑c - d) / 3 = i := by omega
  have e2 : (d + 3 * ↑i + ↑c - d) % 3 = c := by omega
  congr 1
  · exact Fin.ext e1
  · exact Fin.ext e2
theorem ofFn_readRecs (mem : Mem w) (d n : ℕ) :
    List.ofFn (OblivCircuit.readRecs w 3 n d mem) = arr mem d n := by
  rw [List.ofFn_eq_map, arr, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl
theorem tapeNE {W : Type} : ∀ c : Circuit W, Nonempty (Circuit.Tape c)
  | [] => ⟨PUnit.unit⟩
  | g :: c => let ⟨t⟩ := tapeNE c; ⟨(⟨0, g.m_pos⟩, t)⟩
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : (cCc (w := w) d2 n2 sc t m₁ m₂ src).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _) (det_bpC _ _))
structure CLay (d2 n2 sc m₁ m₂ src : ℕ) : Prop where
  h1 : d2 + 3 * n2 ≤ src ∨ src + 3 * (n2 + m₁ + m₂) ≤ d2
  h2 : sc + 3 * (m₁ + m₂) ≤ src ∨ src + 3 * (n2 + m₁ + m₂) ≤ sc
def SR (sc t m₁ m₂ : ℕ) (mem : Mem w) : List (Ent w) :=
  (List.range (m₁ + m₂)).map (fun p => srec sc (stTag t m₁ p) mem p)
section cc
variable (d2 n2 sc t m₁ m₂ src : ℕ) (hL : CLay d2 n2 sc m₁ m₂ src) (mem : Mem w)
  (tp : Circuit.Tape (cCc (w := w) d2 n2 sc t m₁ m₂ src))
include hL in
theorem cCc_run :
    (∀ x, x < src ∨ src + 3 * (n2 + m₁ + m₂) ≤ x →
      Circuit.run (cCc d2 n2 sc t m₁ m₂ src) tp mem x = mem x) ∧
    ∃ Y : List (Ent w), Dict.Sorted Y ∧ Y.Perm (arr mem d2 n2 ++ SR sc t m₁ m₂ mem) ∧
      arr (Circuit.run (cCc d2 n2 sc t m₁ m₂ src) tp mem) src (n2 + m₁ + m₂) = bpass Y := by
  rw [run_eq_runD _ (det_cCc d2 n2 sc t m₁ m₂ src), cCc, runD_append, runD_append]
  set N := n2 + m₁ + m₂
  obtain ⟨hf1, ha1⟩ := cpC_spec d2 n2 sc t m₁ m₂ src mem hL.h1 hL.h2
  set m1 := runD (cpC d2 n2 sc t m₁ m₂ src) mem
  obtain ⟨t'⟩ := tapeNE (PerfORAM.sortS (w := w) 3 N src (fun x => x.val))
  obtain ⟨hs1, hs2⟩ := PerfORAM.sortS_spec 3 N src (by norm_num) (fun x => x.val) m1 t'
  rw [run_eq_runD _ (PerfORAM.det_sortS _ _ _ _)] at hs1
  rw [hs1]
  set σ := permOf (network N).comparators
    (fun i => (OptCompact.header (by norm_num) (OblivCircuit.readRecs w 3 N src m1 i)).val)
  set m2 := PerfORAM.writeRecs m1 src (OblivCircuit.readRecs w 3 N src m1 ∘ σ)
  obtain ⟨hf3, ha3⟩ := bpC_spec N src m2
  refine ⟨fun x hx => ?_, List.ofFn (OblivCircuit.readRecs w 3 N src m1 ∘ σ), ?_, ?_, ?_⟩
  · rw [hf3 x hx]
    simp only [m2, PerfORAM.writeRecs]
    rw [dif_neg (by omega)]
    exact hf1 x hx
  · unfold Dict.Sorted
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hs2 (le_of_lt hij)
  · refine (Equiv.Perm.ofFn_comp_perm σ _).trans ?_
    rw [ofFn_readRecs]
    exact List.Perm.of_eq ha1
  · rw [ha3, arr_writeRecs]
include hL in
theorem cCc_perm :
    ((arr (Circuit.run (cCc d2 n2 sc t m₁ m₂ src) tp mem) src (n2 + m₁ + m₂)).filter realE).Perm
      ((arr mem d2 n2).filter realE ++
        (lvE t (readArrAt sc m₁ mem) (readArrAt (sc + 3 * m₁) m₂ mem)).filter realE) := by
  obtain ⟨_, Y, _, hY, hO⟩ := cCc_run d2 n2 sc t m₁ m₂ src hL mem tp
  rw [hO, ← sr_filter, ← List.filter_append]
  exact ((bpass_perm Y).trans hY).filter realE
include hL in
theorem cCc_bspec :
    BSpec (fun e => e ∈ arr mem d2 n2 ∨ e ∈ lvE t (readArrAt sc m₁ mem) (readArrAt (sc + 3 * m₁) m₂ mem))
      (arr (Circuit.run (cCc d2 n2 sc t m₁ m₂ src) tp mem) src (n2 + m₁ + m₂)) := by
  obtain ⟨_, Y, hs, hY, hO⟩ := cCc_run d2 n2 sc t m₁ m₂ src hL mem tp
  have hSR : ∀ e, key e < 2 ^ w - 1 → (e ∈ SR sc t m₁ m₂ mem ↔
      e ∈ lvE t (readArrAt sc m₁ mem) (readArrAt (sc + 3 * m₁) m₂ mem)) := by
    intro e he
    rw [← mem_filter_real he, SR, sr_filter, mem_filter_real he]
  have hm : ∀ e, key e < 2 ^ w - 1 → (e ∈ Y ↔
      (e ∈ arr mem d2 n2 ∨ e ∈ lvE t (readArrAt sc m₁ mem) (readArrAt (sc + 3 * m₁) m₂ mem))) := by
    intro e he
    rw [hY.mem_iff, List.mem_append, hSR e he]
  rw [hO]
  refine ⟨bpass_sorted Y hs, fun e he => (bpass_perm Y).mem_iff.trans (hm e he), ?_⟩
  intro k e hf hk e' hU hke
  exact bpass_first Y hs k e hf e' ((hm e' (by rw [hke]; exact hk)).2 hU) hke
end cc
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : (cCc (w := w) d2 n2 sc t m₁ m₂ src).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := cpG_len (w := w) d2 n2 sc t m₁ src a; omega)
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num)))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cCc (d2 n2 sc t m₁ m₂ src : ℕ) :
    (cCc (w := w) d2 n2 sc t m₁ m₂ src).cost ≤
      9 * (n2 + m₁ + m₂) + 10 ^ 65 * 3 * (n2 + m₁ + m₂) * Nat.clog 2 (n2 + m₁ + m₂) + 6 * (n2 + m₁ + m₂) := by
  rw [cCc, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * (n2 + m₁ + m₂))).map (cpG (w := w) d2 n2 sc t m₁ src))
    (B := 3) fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := cpG_len (w := w) d2 n2 sc t m₁ src a; omega
  simp only [List.length_map, List.length_range] at h1
  have h2 := PerfORAM.cost_sortS (w := w) 3 (n2 + m₁ + m₂) src (fun x => x.val)
  have h3 := cost_bpC (w := w) (n2 + m₁ + m₂) src
  unfold cpC; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_bpC : ∀ (n d : ℕ), CkPos.PosAr (bpC (w := w) d n)
  | 0, _ => CkPos.pos_nil
  | 1, _ => CkPos.pos_nil
  | n + 2, d => CkPos.pos_append (pos_bpC (n + 1) (d + 3)) (CkPos.pos_opC _ _ _ (by simp [six]))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cCc (d2 n2 sc t m₁ m₂ src : ℕ) : CkPos.PosAr (cCc (w := w) d2 n2 sc t m₁ m₂ src) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append
    (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _)) (pos_bpC _ _))
section rcon
variable {m₁ m₂ : ℕ} (a : Access.APar w) (p : Rebuild.RPar w) (nT n2 nE : ℕ → ℕ) (d2 : ℕ)
  (hC : ∀ c, p.cC c = cCc d2 (n2 c) (a.cbase (p.tj c) + 3 * nT (p.tj c)) (p.tj c) m₁ m₂ p.src)
  (hE : ∀ c, nE c = n2 c + m₁ + m₂)
  (hL : ∀ c, CLay d2 (n2 c) (a.cbase (p.tj c) + 3 * nT (p.tj c)) m₁ m₂ p.src)
include hC in
theorem run_cC (c : ℕ) (t : Circuit.Tape (p.cC c)) (m : Mem w) :
    ∃ tp : Circuit.Tape (cCc (w := w) d2 (n2 c) (a.cbase (p.tj c) + 3 * nT (p.tj c)) (p.tj c) m₁ m₂ p.src),
      Circuit.run (p.cC c) t m =
        Circuit.run (cCc d2 (n2 c) (a.cbase (p.tj c) + 3 * nT (p.tj c)) (p.tj c) m₁ m₂ p.src) tp m := by
  obtain ⟨tp⟩ := tapeNE (cCc (w := w) d2 (n2 c) (a.cbase (p.tj c) + 3 * nT (p.tj c)) (p.tj c) m₁ m₂ p.src)
  refine ⟨tp, ?_⟩
  rw [run_eq_runD _ (by rw [hC c]; exact det_cCc _ _ _ _ _ _ _) t m, hC c, run_eq_runD _ (det_cCc _ _ _ _ _ _ _)]
include hC hE hL in
theorem rcon_cC_B : ∀ c (t : Circuit.Tape (p.cC c)) (m : Mem w),
    BSpec (fun e => e ∈ arr m d2 (n2 c) ∨ e ∈ lvE (p.tj c)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c)) m₁ m)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c) + 3 * m₁) m₂ m))
      (arr (Circuit.run (p.cC c) t m) p.src (nE c)) := by
  intro c t m
  obtain ⟨tp, e⟩ := run_cC a p nT n2 d2 hC c t m
  rw [e, hE c]
  exact cCc_bspec _ _ _ _ _ _ _ (hL c) m tp
include hC hE hL in
theorem rcon_cC_perm : ∀ c (t : Circuit.Tape (p.cC c)) (m : Mem w),
    ((arr (Circuit.run (p.cC c) t m) p.src (nE c)).filter realE).Perm
      ((arr m d2 (n2 c)).filter realE ++ (lvE (p.tj c)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c)) m₁ m)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c) + 3 * m₁) m₂ m)).filter realE) := by
  intro c t m
  obtain ⟨tp, e⟩ := run_cC a p nT n2 d2 hC c t m
  rw [e, hE c]
  exact cCc_perm _ _ _ _ _ _ _ (hL c) m tp
end rcon
end Headline.CircC
end
section
set_option autoImplicit false
namespace Headline.CircA
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.Access OblivCircuit OptCompactLib
variable {w : ℕ}
theorem realE_dumE : realE (dumE (w := w)) = false := by
  simp [dumE, realE, key, dumW_val]
theorem drop_real : ∀ (n : ℕ) (S : List (Ent w)), Dict.Sorted S → S.countP realE ≤ n →
    ∀ e ∈ S.drop n, realE e = false
  | 0, S, _, hc, e, he => by
    rw [List.drop_zero] at he
    by_contra h
    rw [Bool.not_eq_false] at h
    have := List.countP_pos_iff.2 ⟨e, he, h⟩
    omega
  | n + 1, [], _, _, e, he => by simp at he
  | n + 1, x :: xs, hs, hc, e, he => by
    unfold Dict.Sorted at hs
    rw [List.pairwise_cons] at hs
    rw [List.drop_succ_cons] at he
    by_cases hx : realE x = true
    · rw [List.countP_cons, if_pos hx] at hc
      exact drop_real n xs hs.2 (by omega) e he
    · by_contra h
      rw [Bool.not_eq_false] at h
      have h1 := hs.1 e (List.mem_of_mem_drop he)
      simp only [realE, decide_eq_true_eq, not_lt] at h hx
      omega
theorem filter_take_real (n : ℕ) (S : List (Ent w)) (hs : Dict.Sorted S) (hc : S.countP realE ≤ n) :
    (S.take n).filter realE = S.filter realE := by
  conv_rhs => rw [← List.take_append_drop n S]
  rw [List.filter_append]
  have : (S.drop n).filter realE = [] :=
    List.filter_eq_nil_iff.2 fun e he => by simp [drop_real n S hs hc e he]
  rw [this, List.append_nil]
theorem arr_take (m : Mem w) (d n N : ℕ) (h : n ≤ N) : (arr m d N).take n = arr m d n := by
  simp only [arr, ← List.map_take, List.take_range, Nat.min_eq_left h]
end Headline.CircA
end
section
set_option autoImplicit false
namespace Headline.CircA1
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA
variable {w : ℕ}
def ldL (dr : Ent w → Bool) (V : List (Ent w)) : List (Ent w) :=
  (List.finRange V.length).map fun j => ldRec dr j.1 (V[j.1]'j.2)
theorem mem_ldL {dr : Ent w → Bool} {V : List (Ent w)} {r : Ent w} :
    r ∈ ldL dr V ↔ ∃ (j : ℕ) (h : j < V.length), r = ldRec dr j V[j] := by
  simp only [ldL, List.mem_map]
  constructor
  · rintro ⟨j, -, rfl⟩; exact ⟨j, j.2, rfl⟩
  · rintro ⟨j, h, rfl⟩; exact ⟨⟨j, h⟩, List.mem_finRange _, rfl⟩
theorem key_ldRec (dr : Ent w → Bool) (j : ℕ) (e : Ent w) : key (ldRec dr j e) = key e := rfl
theorem tg_ldRec (dr : Ent w → Bool) (j : ℕ) (e : Ent w) (h : 2 * j + 1 < 2 ^ w) :
    tg (ldRec dr j e) = 2 * j + (dr e).toNat :=
  val_ofNat (by cases dr e <;> simp <;> omega)
def outN (Y : List (Ent w)) (i : ℕ) : Elem w :=
  if h : i < Y.length then
    if (i = 0 ∨ key (Y.getD (i - 1) dumE) ≠ key Y[i]) ∧ tg Y[i] % 2 = 0 ∧ key Y[i] < 2 ^ w - 1 then
      some (Y[i] 0, Y[i] 2)
    else none
  else none
theorem outN_some {Y : List (Ent w)} {i : ℕ} {k v : Word w} (h : outN Y i = some (k, v)) :
    ∃ hi : i < Y.length, (i = 0 ∨ key (Y.getD (i - 1) dumE) ≠ key Y[i]) ∧ tg Y[i] % 2 = 0 ∧
      Y[i] 0 = k ∧ Y[i] 2 = v := by
  unfold outN at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h1, h2.1, h2.2.1, h.1, h.2⟩
theorem run_first {Y : List (Ent w)} (hs : Dict.Sorted Y) {i j : ℕ} (hi : i < Y.length)
    (hj : j < Y.length) (hij : i < j) (hk : key Y[i] = key Y[j])
    (hf : j = 0 ∨ key (Y.getD (j - 1) dumE) ≠ key Y[j]) : False := by
  unfold Dict.Sorted at hs
  rw [List.pairwise_iff_getElem] at hs
  rcases hf with h0 | hf
  · omega
  · rw [List.getD_eq_getElem _ _ (by omega)] at hf
    by_cases he : i = j - 1
    · subst he; exact hf hk
    · have h1 := hs i (j - 1) hi (by omega) (by omega)
      have h2 := hs (j - 1) j (by omega) hj (by omega)
      exact hf (by omega)
theorem outN_distinct {Y : List (Ent w)} (hs : Dict.Sorted Y) {i j : ℕ} {k v v' : Word w}
    (hi : outN Y i = some (k, v)) (hj : outN Y j = some (k, v')) : i = j := by
  obtain ⟨hi1, hfi, -, hki, -⟩ := outN_some hi
  obtain ⟨hj1, hfj, -, hkj, -⟩ := outN_some hj
  have hk : key Y[i] = key Y[j] := by simp only [key, hki, hkj]
  rcases lt_trichotomy i j with h | h | h
  · exact (run_first hs hi1 hj1 h hk hfj).elim
  · exact h
  · exact (run_first hs hj1 hi1 h hk.symm hfi).elim
theorem findKey_none' {m : ℕ} (S : Fin m → Elem w) (k : Word w) (h : ∀ i v, S i ≠ some (k, v)) :
    findKey S k = none := by
  unfold findKey; rw [dif_neg]; rintro ⟨i, v, hi⟩; exact h i v hi
theorem findKey_uniq {m : ℕ} (S : Fin m → Elem w) (k : Word w) (i : Fin m) (v : Word w)
    (hi : S i = some (k, v)) (hu : ∀ j v', S j = some (k, v') → j = i) : findKey S k = some v := by
  unfold findKey
  have hx : ∃ i v, S i = some (k, v) := ⟨i, v, hi⟩
  rw [dif_pos hx]
  have h2 := Classical.choose_spec (Classical.choose_spec hx)
  have e : S (Classical.choose hx) = S i := congrArg S (hu _ _ h2)
  have h3 : some (k, v) = some (k, Classical.choose (Classical.choose_spec hx)) := hi.symm.trans (e.symm.trans h2)
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h3
  rw [h3]
theorem findKey_outN (dr : Ent w → Bool) (V Z : List (Ent w)) (hZs : Dict.Sorted Z)
    (hZp : Z.Perm (ldL dr V)) (hV : 2 * V.length + 1 < 2 ^ w) (hlen : (bpass Z).length = V.length)
    (n : ℕ) (hVn : V.length = n) (k : Word w) (hk : k.val < 2 ^ w - 1) :
    findKey (fun i : Fin n => outN (bpass Z) i) k =
      (V.find? (fk k.val)).bind fun e => if dr e then none else some (e 2) := by
  subst hVn
  set Y := bpass Z with hYdef
  have hYs : Dict.Sorted Y := bpass_sorted Z hZs
  have hYp : Y.Perm (ldL dr V) := (bpass_perm Z).trans hZp
  have hmem : ∀ r ∈ Y, ∃ (j : ℕ) (h : j < V.length), r = ldRec dr j V[j] := fun r hr =>
    mem_ldL.1 (hYp.subset hr)
  cases hf : V.find? (fk k.val) with
  | none =>
    rw [Option.bind_none]
    refine findKey_none' _ _ fun i v hi => ?_
    obtain ⟨hi1, -, -, hki, -⟩ := outN_some hi
    obtain ⟨j, hj, hr⟩ := hmem _ (List.getElem_mem hi1)
    have h1 := List.find?_eq_none.1 hf V[j] (List.getElem_mem hj)
    apply h1
    have h2 : key Y[i.val] = k.val := by simp only [key, hki]
    rw [hr, key_ldRec] at h2
    simp [fk, h2]
  | some e0 =>
    rw [Option.bind_some]
    obtain ⟨hk0, j0, hj0, he0, hmin⟩ := List.find?_eq_some_iff_getElem.1 hf
    simp only [fk, decide_eq_true_eq] at hk0
    have hex : ldRec dr j0 V[j0] ∈ Y := hYp.symm.subset (mem_ldL.2 ⟨j0, hj0, rfl⟩)
    have hsome : (Y.find? (fk k.val)).isSome := by
      rw [List.find?_isSome]; exact ⟨_, hex, by simp [fk, key_ldRec, he0, hk0]⟩
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨hkr0, i0, hi0, hYi0, hmin'⟩ := List.find?_eq_some_iff_getElem.1 hr0
    simp only [fk, decide_eq_true_eq] at hkr0
    have hle := bpass_first Z hZs k.val r0 (by rw [← hYdef]; exact hr0) (ldRec dr j0 V[j0])
      (hZp.symm.subset (mem_ldL.2 ⟨j0, hj0, rfl⟩)) (by rw [key_ldRec, he0, hk0])
    obtain ⟨j1, hj1, hr1⟩ := hmem r0 (by rw [← hYi0]; exact List.getElem_mem hi0)
    have hk1 : key V[j1] = k.val := by rw [← key_ldRec dr j1, ← hr1, hkr0]
    have hj01 : j0 ≤ j1 := by
      by_contra hc
      have := hmin j1 (by omega)
      simp [fk, hk1] at this
    rw [hr1, tg_ldRec _ _ _ (by omega), tg_ldRec _ _ _ (by omega)] at hle
    have hj10 : j1 = j0 := by
      have := Bool.toNat_le (dr V[j1]); have := Bool.toNat_le (dr V[j0]); omega
    subst hj10
    rw [he0] at hr1
    have hfirst : i0 = 0 ∨ key (Y.getD (i0 - 1) dumE) ≠ key Y[i0] := by
      rcases Nat.eq_zero_or_pos i0 with h | h
      · exact Or.inl h
      · right
        rw [List.getD_eq_getElem _ _ (by omega)]
        have := hmin' (i0 - 1) (by omega)
        simp only [fk, Bool.not_eq_true', decide_eq_false_iff_not] at this
        rw [hYi0, hkr0]; exact this
    have huniq : ∀ (i : Fin V.length) v', outN Y i = some (k, v') → i.val = i0 := by
      intro i v' hi
      obtain ⟨hi1, hfi, -, hki, -⟩ := outN_some hi
      have hkey : key Y[i.val] = k.val := by simp only [key, hki]
      rcases lt_trichotomy i.val i0 with h | h | h
      · have := hmin' i h
        simp [fk, hkey] at this
      · exact h
      · exact (run_first hYs hi0 hi1 h (by rw [hYi0, hkr0, hkey]) hfi).elim
    have hY0 : Y[i0] = ldRec dr j1 e0 := by rw [hYi0, hr1]
    have htg : tg Y[i0] = 2 * j1 + (dr e0).toNat := by rw [hY0]; exact tg_ldRec _ _ _ (by omega)
    have hi0V : i0 < V.length := by rw [← hlen]; exact hi0
    by_cases hd : dr e0 = true
    · rw [if_pos hd]
      refine findKey_none' _ _ fun i v hi => ?_
      have := huniq i v hi
      obtain ⟨hi1, -, hev, -, -⟩ := outN_some hi
      have : tg Y[i0] % 2 = 0 := by simpa [this] using hev
      rw [htg, hd] at this; simp at this
    · rw [if_neg hd]
      refine findKey_uniq _ _ ⟨i0, hi0V⟩ (e0 2) ?_ fun j v' hj => Fin.ext (huniq j v' hj)
      show outN Y i0 = some (k, e0 2)
      unfold outN
      rw [dif_pos hi0, if_pos ⟨hfirst, by rw [htg]; simp [hd], by rw [hYi0, hkr0]; exact hk⟩, hY0]
      have h0 : ldRec dr j1 e0 0 = k := Fin.ext (by rw [← hr1]; exact hkr0)
      rw [h0]; rfl
theorem arr_eq_map (m : Mem w) (b n : ℕ) :
    arr m b n = ((List.range n).map (fun j => b + 3 * j)).map (fun a => entAt m a 0) := by
  simp only [arr, List.map_map]; apply List.map_congr_left; intro j _
  funext c; simp [entAt]
theorem viewL_eq (m : Mem w) : ∀ n i c, viewL m n i c = (vAdL n i c).map (fun a => entAt m a 0)
  | 0, _, _ => rfl
  | n + 1, i, c => by
    simp only [viewL, vAdL, List.map_append, viewL_eq m n (i + 1) (c / 2)]
    congr 1
    split_ifs
    · exact arr_eq_map m _ _
    · rfl
theorem dview_eq (m : Mem w) (lv c bB nB : ℕ) :
    dview m lv c bB nB = (vAd lv c bB nB).map (fun a => entAt m a 0) := by
  simp only [dview, vAd, List.map_append, viewL_eq, arr_eq_map]
theorem dview_img (mem : Mem w) (xo lv c bB nB : ℕ) :
    dview (fun b => mem (xo + b - 0)) lv c bB nB =
      ((vAd lv c bB nB).map (xo + ·)).map (fun a => entAt mem a 0) := by
  rw [dview_eq, List.map_map]; apply List.map_congr_left; intro a _
  funext c; simp [entAt]; congr 1; omega
open OblivCircuit OptCompactLib
theorem decElem_encElem' (hw : 1 ≤ w) (e : Elem w) : decElem (encElem e) = e := by
  rcases e with _ | ⟨k, v⟩
  · unfold decElem encElem
    rw [if_neg]
    intro h
    have := congrArg Fin.val h
    simp only [OblivRAM.Word.zero, OblivRAM.Word.ofNat] at this
    have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    omega
  · simp [decElem, encElem]
theorem ldL_map (dr : Ent w → Bool) (A : List ℕ) (f : ℕ → Ent w) :
    ldL dr (A.map f) = (List.range A.length).map (fun j => ldRec dr j (f (A.getD j 0))) := by
  apply List.ext_getElem
  · simp [ldL]
  · intro j h1 h2
    simp only [ldL, List.getElem_map, List.getElem_finRange, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h2)]
    rfl
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem ldC_spec (A : List ℕ) (W : ℕ) (dr : Ent w → Bool) (mem : Mem w)
    (hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b) :
    (∀ x, x < W ∨ W + 3 * A.length ≤ x → runD (ldC A W dr) mem x = mem x) ∧
      arr (runD (ldC A W dr) mem) W A.length =
        (List.range A.length).map (fun j => ldRec dr j (entAt mem (A.getD j 0) 0)) := by
  set gs := (List.range (3 * A.length)).map (ldG (w := w) A W dr)
  have hts : gs.map CExt.CG.t = (List.range (3 * A.length)).map (W + ·) := by
    simp only [gs, List.map_map]; rfl
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hsrc : ∀ b < 3 * A.length, ∀ x ∈ (ldG (w := w) A W dr b).src, x + 3 ≤ W + 2 ∨ W + 3 * A.length ≤ x := by
    intro b hb x hx
    have hm : A.getD (b / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have := hA _ hm
    simp only [ldG, List.mem_cons, List.mem_nil_iff, or_false] at hx
    omega
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    have := hsrc b hb _ hm
    simp only [ldG] at this
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  refine ⟨fun x hx => hf x ?_, ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · show arr (runD (CExt.passC gs) mem) W A.length = _
    rw [arr]
    apply List.map_congr_left; intro j hj
    rw [List.mem_range] at hj
    funext c
    simp only [entAt]
    have hc := c.2
    have := hv (ldG A W dr (3 * j + c)) (List.mem_map.2 ⟨3 * j + c, List.mem_range.2 (by omega), rfl⟩)
    simp only [ldG] at this
    rw [show W + 3 * ↑j + ↑c = W + (3 * ↑j + ↑c) by ring, this]
    have e1 : (3 * j + ↑c) / 3 = j := by omega
    have e2 : (⟨(3 * j + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
    simp only [e1, e2, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    congr 2
    funext c'; fin_cases c' <;> simp [entAt]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem otC_spec (W n d1 : ℕ) (hw : 1 ≤ w) (mem : Mem w) (hd : W + 3 * n ≤ d1 ∨ d1 + 3 * n ≤ W) :
    (∀ x, x < d1 ∨ d1 + 3 * n ≤ x → runD (otC W n d1) mem x = mem x) ∧
      ∀ i : Fin n, readArrAt d1 n (runD (otC W n d1) mem) i = outN (arr mem W n) i := by
  set gs := (List.range (3 * n)).map (otG (w := w) W d1)
  have hts : gs.map CExt.CG.t = (List.range (3 * n)).map (d1 + ·) := by
    simp only [gs, List.map_map]; rfl
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    simp only [otG, List.mem_cons, List.mem_nil_iff, or_false] at hm
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  refine ⟨fun x hx => hf x ?_, fun i => ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · have hi := i.2
    have hval : ∀ c : Fin 3, runD (CExt.passC gs) mem (d1 + 3 * ↑i + ↑c) =
        encElem (otF i (mem (W + 3 * i)) (mem (W + 3 * i + 1)) (mem (W + 3 * i + 2))
          (mem (W + 3 * (i - 1)))) c := by
      intro c
      have hc := c.2
      have := hv (otG W d1 (3 * i + c)) (List.mem_map.2 ⟨3 * i + c, List.mem_range.2 (by omega), rfl⟩)
      simp only [otG] at this
      rw [show d1 + 3 * ↑i + ↑c = d1 + (3 * ↑i + ↑c) by ring, this]
      have e1 : (3 * ↑i + ↑c) / 3 = (i : ℕ) := by omega
      have e2 : (⟨(3 * ↑i + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
      simp only [e1, e2, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    show decElem (fun j => runD (CExt.passC gs) mem (d1 + 3 * ↑i + ↑j)) = _
    simp only [hval]
    rw [show (fun c : Fin 3 => encElem (otF (↑i) (mem (W + 3 * ↑i)) (mem (W + 3 * ↑i + 1))
        (mem (W + 3 * ↑i + 2)) (mem (W + 3 * (↑i - 1)))) c) = encElem (otF (↑i) (mem (W + 3 * ↑i))
        (mem (W + 3 * ↑i + 1)) (mem (W + 3 * ↑i + 2)) (mem (W + 3 * (↑i - 1)))) from rfl,
      decElem_encElem' hw]
    unfold outN otF
    rw [dif_pos (by rw [arr_length]; exact hi)]
    have hY : (arr mem W n)[(i : ℕ)]'(by rw [arr_length]; exact hi) = entAt mem W i := by
      rw [arr_getElem]
    have hP : (i : ℕ) = 0 ∨ key ((arr mem W n).getD (↑i - 1) dumE) = (mem (W + 3 * (↑i - 1))).val := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · exact Or.inl h
      · right; rw [List.getD_eq_getElem _ _ (by rw [arr_length]; omega), arr_getElem]; simp [key, entAt]
    simp only [hY, key, tg, entAt]
    by_cases h0 : (i : ℕ) = 0
    · simp [h0]
    · rcases hP with h | h
      · exact absurd h h0
      · simp only [key] at h
        rw [h]
        have e0 : (((0 : Fin 3) : ℕ)) = 0 := rfl
        have e1 : (((1 : Fin 3) : ℕ)) = 1 := rfl
        have e2 : (((2 : Fin 3) : ℕ)) = 2 := rfl
        simp only [e0, e1, e2, Nat.add_zero]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : (cA1c (w := w) A W d1 dr).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _)
    (det_append (det_bpC _ _) (CExt.det_passC _)))
structure A1Lay (A : List ℕ) (W d1 : ℕ) : Prop where
  hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b
  hAd : ∀ b ∈ A, b + 3 ≤ d1 ∨ d1 + 3 * A.length ≤ b
  hd : W + 3 * A.length ≤ d1 ∨ d1 + 3 * A.length ≤ W
section ca1
variable (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) (hL : A1Lay A W d1) (mem : Mem w)
  (tp : Circuit.Tape (cA1c (w := w) A W d1 dr))
include hL in
theorem cA1c_run (hw : 1 ≤ w) :
    (∀ x, (x < W ∨ W + 3 * A.length ≤ x) → (x < d1 ∨ d1 + 3 * A.length ≤ x) →
      Circuit.run (cA1c A W d1 dr) tp mem x = mem x) ∧
    ∃ Z : List (Ent w), Dict.Sorted Z ∧ Z.Perm (ldL dr (A.map fun b => entAt mem b 0)) ∧
      readArrAt d1 A.length (Circuit.run (cA1c A W d1 dr) tp mem) = fun i : Fin A.length => outN (bpass Z) i := by
  rw [run_eq_runD _ (det_cA1c A W d1 dr), cA1c, runD_append, runD_append, runD_append]
  set n := A.length
  obtain ⟨hf1, ha1⟩ := ldC_spec A W dr mem hL.hA
  set m1 := runD (ldC A W dr) mem
  obtain ⟨t'⟩ := tapeNE (PerfORAM.sortS (w := w) 3 n W (fun x => x.val))
  obtain ⟨hs1, hs2⟩ := PerfORAM.sortS_spec 3 n W (by norm_num) (fun x => x.val) m1 t'
  rw [run_eq_runD _ (PerfORAM.det_sortS _ _ _ _)] at hs1
  rw [hs1]
  set σ := permOf (network n).comparators
    (fun i => (OptCompact.header (by norm_num) (OblivCircuit.readRecs w 3 n W m1 i)).val)
  set m2 := PerfORAM.writeRecs m1 W (OblivCircuit.readRecs w 3 n W m1 ∘ σ)
  obtain ⟨hf3, ha3⟩ := bpC_spec n W m2
  set m3 := runD (bpC W n) m2
  obtain ⟨hf4, ha4⟩ := otC_spec W n d1 hw m3 hL.hd
  refine ⟨fun x hx1 hx2 => ?_, List.ofFn (OblivCircuit.readRecs w 3 n W m1 ∘ σ), ?_, ?_, ?_⟩
  · rw [hf4 x hx2, hf3 x hx1]
    simp only [m2, PerfORAM.writeRecs]
    rw [dif_neg (by omega)]
    exact hf1 x hx1
  · unfold Dict.Sorted
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hs2 (le_of_lt hij)
  · refine (Equiv.Perm.ofFn_comp_perm σ _).trans ?_
    rw [ofFn_readRecs, ldL_map]
    exact List.Perm.of_eq ha1
  · funext i
    rw [ha4 i, ha3, arr_writeRecs]
include hL in
theorem cA1c_D1 (hw : 1 ≤ w) (hn : 2 * A.length + 1 < 2 ^ w) :
    DistinctKeys (readArrAt d1 A.length (Circuit.run (cA1c A W d1 dr) tp mem)) ∧
    ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 →
      findKey (readArrAt d1 A.length (Circuit.run (cA1c A W d1 dr) tp mem)) k =
        ((A.map fun b => entAt mem b 0).find? (fk k.val)).bind
          fun e => if dr e then none else some (e 2) := by
  obtain ⟨_, Z, hZs, hZp, hO⟩ := cA1c_run A W d1 dr hL mem tp hw
  rw [hO]
  have hlen : (bpass Z).length = (A.map fun b => entAt mem b 0).length := by
    rw [(bpass_perm Z).length_eq, hZp.length_eq]; simp [ldL]
  refine ⟨fun i j k v v' hi hj => Fin.ext (outN_distinct (bpass_sorted Z hZs) hi hj), fun k hk => ?_⟩
  exact findKey_outN dr (A.map fun b => entAt mem b 0) Z hZs hZp (by simpa using hn) hlen A.length
    (List.length_map _) k hk
end ca1
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : CkPos.PosAr (cA1c (w := w) A W d1 dr) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))
    (CkPos.pos_append (pos_bpC _ _) (CkPos.pos_passC _)))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) : (cA1c (w := w) A W d1 dr).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [ldG])
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (arity_append
      (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num))
      (CExt.arity_passC _ fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [otG])))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) :
    (cA1c (w := w) A W d1 dr).cost ≤
      12 * A.length + 10 ^ 65 * 3 * A.length * Nat.clog 2 A.length + 6 * A.length + 15 * A.length := by
  rw [cA1c, cost_append, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * A.length)).map (ldG (w := w) A W dr))
    (B := 4) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [ldG]
  have h4 := CExt.cost_passC ((List.range (3 * A.length)).map (otG (w := w) W d1))
    (B := 5) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [otG]
  simp only [List.length_map, List.length_range] at h1 h4
  have h2 := PerfORAM.cost_sortS (w := w) 3 A.length W (fun x => x.val)
  have h3 := cost_bpC (w := w) A.length W
  unfold ldC otC; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_passC {gs : List (CExt.CG (OblivRAM.Word w))} {g : OblivCircuit.Gate (OblivRAM.Word w)}
    (hg : g ∈ CExt.passC gs) (i : Fin g.k) : ∃ cg ∈ gs, g.addr i ∈ cg.t :: cg.src := by
  simp only [CExt.passC, seqC, List.mem_flatten, List.mem_map] at hg
  obtain ⟨_, ⟨cg, hcg, rfl⟩, hg⟩ := hg
  simp only [CExt.cellC, opC, List.mem_singleton] at hg
  subst hg
  exact ⟨cg, hcg, List.mem_dedup.1 (List.get_mem _ i)⟩
theorem addr_cA1c (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) :
    ∀ g ∈ cA1c (w := w) A W d1 dr, ∀ i,
      (W ≤ g.addr i ∧ g.addr i < W + 3 * A.length) ∨ (d1 ≤ g.addr i ∧ g.addr i < d1 + 3 * A.length) ∨
        ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    simp only [ldG, List.mem_cons, List.mem_nil_iff, or_false] at hm
    have hb : A.getD (a / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    rcases hm with h | h | h | h
    · left; omega
    · right; right; exact ⟨_, hb, by omega, by omega⟩
    · right; right; exact ⟨_, hb, by omega, by omega⟩
    · right; right; exact ⟨_, hb, by omega, by omega⟩
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 A.length W _ (by norm_num) g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_bpC _ _ g hg i
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    simp only [otG, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with h | h | h | h | h
    · right; left; omega
    all_goals (left; omega)
theorem run_split {c₁ c₂ cc : Circuit (OblivRAM.Word w)} (he : cc = c₁ ++ c₂) (t : Circuit.Tape cc)
    (m : Mem w) : ∃ t₁ t₂, Circuit.run cc t m = Circuit.run c₂ t₂ (Circuit.run c₁ t₁ m) := by
  subst he; exact ⟨_, _, OptShuffleAux.run_append _ _ t m⟩
end Headline.CircA1
end
section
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
section
set_option autoImplicit false
namespace PerfORAM
open OblivCircuit
variable {W : Type}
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
end PerfORAM
end
section
set_option autoImplicit false
namespace Headline.CircB
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
variable {w : ℕ}
theorem pre_lt {α : Type} (Z : List (Option α)) (n : ℕ)
    (hpre : ∀ i j (hi : i < Z.length) (hj : j < Z.length), i ≤ j → (Z[j]).isSome → (Z[i]).isSome)
    (hc : Z.countP (fun o => o.isSome) ≤ n) (j : ℕ) (hj : j < Z.length) (hs : (Z[j]).isSome) : j < n := by
  have h1 : (Z.take (j + 1)).countP (fun o => o.isSome) = j + 1 := by
    rw [List.countP_eq_length.2]
    · simp; omega
    · intro o ho
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      rw [List.getElem_take]
      simp only [List.length_take] at hi
      exact hpre i j (by omega) hj (by omega) hs
  have h2 := (List.take_sublist (j + 1) Z).countP_le (p := fun o => o.isSome)
  omega
theorem nd_pos {α β : Type} (g : α → Option β) {b : β} :
    ∀ (l : List α), (l.filterMap g).Nodup → ∀ i j (hi : i < l.length) (hj : j < l.length),
      g l[i] = some b → g l[j] = some b → i = j
  | [], _, i, _, hi, _, _, _ => absurd hi (by simp)
  | a :: t, hn, i, j, hi, hj, h1, h2 => by
    have hrest : (t.filterMap g).Nodup := by
      rw [List.filterMap_cons] at hn
      split at hn
      · exact hn
      · exact (List.nodup_cons.1 hn).2
    have hnot : g a = some b → b ∉ t.filterMap g := by
      intro ha
      rw [List.filterMap_cons, ha] at hn
      exact (List.nodup_cons.1 hn).1
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
      exact absurd (List.mem_filterMap.2 ⟨_, List.getElem_mem _, h2⟩) (hnot h1)
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
      exact absurd (List.mem_filterMap.2 ⟨_, List.getElem_mem _, h1⟩) (hnot h2)
    · simp only [List.getElem_cons_succ] at h1 h2
      simp only [List.length_cons] at hi hj
      have := nd_pos g t hrest i j (by omega) (by omega) h1 h2
      omega
def kOf (e : Elem w) : Option (Word w) := e.map Prod.fst
theorem keys_nodup {n : ℕ} (S : Fin n → Elem w) (h : DistinctKeys S) :
    ((List.ofFn S).filterMap kOf).Nodup := by
  rw [List.ofFn_eq_map, List.filterMap_map]
  refine (List.nodup_finRange n).filterMap ?_
  intro i j k hi hj
  simp only [Function.comp_apply, kOf, Option.mem_def, Option.map_eq_some_iff] at hi hj
  obtain ⟨⟨k1, v1⟩, h1, rfl⟩ := hi
  obtain ⟨⟨k2, v2⟩, h2, e⟩ := hj
  simp only at e; subst e
  exact h i j _ _ _ h1 h2
theorem findKey_iff {n : ℕ} (S : Fin n → Elem w) (h : DistinctKeys S) (k v : Word w) :
    findKey S k = some v ↔ ∃ i, S i = some (k, v) := by
  constructor
  · intro hf
    unfold findKey at hf
    split_ifs at hf with hx
    · have h2 := Classical.choose_spec (Classical.choose_spec hx)
      simp only [Option.some.injEq] at hf
      rw [hf] at h2
      exact ⟨_, h2⟩
  · rintro ⟨i, hi⟩
    exact CircA1.findKey_uniq S k i v hi (fun j v' hj => h j i k v' v hj hi)
theorem findKey_none_iff {n : ℕ} (S : Fin n → Elem w) (k : Word w) :
    findKey S k = none ↔ ∀ i v, S i ≠ some (k, v) := by
  constructor
  · intro hf i v hi
    unfold findKey at hf
    rw [dif_pos ⟨i, v, hi⟩] at hf
    cases hf
  · exact CircA1.findKey_none' S k
def SrcD (As : List (Σ n, Fin n → Elem w)) : Prop :=
  (∀ A ∈ As, DistinctKeys A.2) ∧
    As.Pairwise (fun A B => ∀ i j (k v v' : Word w), A.2 i = some (k, v) → B.2 j = some (k, v') → False)
theorem nwFind_iff (k v : Word w) : ∀ (As : List (Σ n, Fin n → Elem w)), SrcD As →
    (nwFind k As = some v ↔ ∃ A ∈ As, ∃ i, A.2 i = some (k, v))
  | [], _ => by simp [nwFind]
  | A :: As, ⟨hD, hP⟩ => by
    have ih := nwFind_iff k v As ⟨fun B hB => hD B (List.mem_cons_of_mem _ hB), (List.pairwise_cons.1 hP).2⟩
    simp only [nwFind, List.mem_cons, exists_eq_or_imp]
    rw [← findKey_iff A.2 (hD A List.mem_cons_self), ← ih]
    cases hA : findKey A.2 k with
    | none => simp
    | some v0 =>
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · intro e; exact Or.inl e
      · rintro (e | e)
        · exact e
        · exfalso
          obtain ⟨i, hi⟩ := (findKey_iff A.2 (hD A List.mem_cons_self) k v0).1 hA
          obtain ⟨B, hB, j, hj⟩ := ih.1 e
          exact (List.pairwise_cons.1 hP).1 B hB i j k v0 v hi hj
def flatS (As : List (Σ n, Fin n → Elem w)) : List (Elem w) := As.flatMap fun A => List.ofFn A.2
theorem mem_flatS (As : List (Σ n, Fin n → Elem w)) (x : Elem w) :
    x ∈ flatS As ↔ ∃ A ∈ As, ∃ i, A.2 i = x := by
  simp [flatS, List.mem_flatMap, List.mem_ofFn]
theorem flatS_nodup (As : List (Σ n, Fin n → Elem w)) (h : SrcD As) : ((flatS As).filterMap kOf).Nodup := by
  rw [flatS, List.filterMap_flatMap, List.nodup_flatMap]
  refine ⟨fun A hA => keys_nodup A.2 (h.1 A hA), ?_⟩
  refine h.2.imp fun {A B} hAB => ?_
  intro k hA hB
  obtain ⟨x, hx, ex⟩ := List.mem_filterMap.1 hA
  obtain ⟨y, hy, ey⟩ := List.mem_filterMap.1 hB
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
  simp only [kOf, Option.map_eq_some_iff] at ex ey
  obtain ⟨⟨k1, v1⟩, h1, rfl⟩ := ex
  obtain ⟨⟨k2, v2⟩, h2, e⟩ := ey
  simp only at e; subst e
  exact hAB i j _ _ _ h1 h2
theorem countP_ofFn {n : ℕ} (S : Fin n → Elem w) :
    (List.ofFn S).countP (fun o => o.isSome) = (Finset.univ.filter fun i => (S i).isSome).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter, Finset.card_filter,
    Finset.sum_boole]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i; simp
theorem flatS_count (As : List (Σ n, Fin n → Elem w)) :
    (flatS As).countP (fun o => o.isSome) =
      (As.map fun A => (Finset.univ.filter fun i => (A.2 i).isSome).card).sum := by
  rw [flatS, List.countP_flatMap]
  congr 1
  apply List.map_congr_left; intro A _
  exact countP_ofFn A.2
open OblivCircuit OptCompactLib
theorem map_range_getD {β : Type} (A : List ℕ) (f : ℕ → β) :
    A.map f = (List.range A.length).map (fun j => f (A.getD j 0)) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem gC_spec (A : List ℕ) (W : ℕ) (mem : Mem w)
    (hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b) :
    (∀ x, x < W ∨ W + 3 * A.length ≤ x → runD (gC A W) mem x = mem x) ∧
      arr (runD (gC A W) mem) W A.length = A.map (fun b => nrm (entAt mem b 0)) := by
  set gs := (List.range (3 * A.length)).map (gG (w := w) A W)
  have hts : gs.map CExt.CG.t = (List.range (3 * A.length)).map (W + ·) := by
    simp only [gs, List.map_map]; rfl
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hsrc : ∀ b < 3 * A.length, ∀ x ∈ (gG (w := w) A W b).src, x + 3 ≤ W + 2 ∨ W + 3 * A.length ≤ x := by
    intro b hb x hx
    have hm : A.getD (b / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have := hA _ hm
    simp only [gG, List.mem_cons, List.mem_nil_iff, or_false] at hx
    omega
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    have := hsrc b hb _ hm
    simp only [gG] at this
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  refine ⟨fun x hx => hf x ?_, ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · show arr (runD (CExt.passC gs) mem) W A.length = _
    rw [arr, map_range_getD A]
    apply List.map_congr_left; intro j hj
    rw [List.mem_range] at hj
    funext c
    simp only [entAt]
    have hc := c.2
    have := hv (gG A W (3 * j + c)) (List.mem_map.2 ⟨3 * j + c, List.mem_range.2 (by omega), rfl⟩)
    simp only [gG] at this
    rw [show W + 3 * ↑j + ↑c = W + (3 * ↑j + ↑c) by ring, this]
    have e1 : (3 * j + ↑c) / 3 = j := by omega
    have e2 : (⟨(3 * j + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
    simp only [e1, e2, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
    congr 2
    funext c'; fin_cases c' <;> simp [entAt]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).Deterministic := CExt.det_passC _
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).MaxArity 8 :=
  CExt.arity_passC _ fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [gG]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_gC (A : List ℕ) (W : ℕ) : (gC (w := w) A W).cost ≤ 12 * A.length := by
  have h1 := CExt.cost_passC ((List.range (3 * A.length)).map (gG (w := w) A W))
    (B := 4) fun g hg => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; simp [gG]
  simp only [List.length_map, List.length_range] at h1
  unfold gC; omega
theorem ofNat1_ne (hw : 1 ≤ w) : (Word.ofNat w 1 : OblivRAM.Word w) ≠ OblivRAM.Word.zero w := by
  intro h
  have := congrArg Fin.val h
  simp only [OblivRAM.Word.zero, OblivRAM.Word.ofNat] at this
  have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  omega
theorem dec_nrm (hw : 1 ≤ w) (e : Ent w) : decElem (nrm e) = decElem e :=
  CircA1.decElem_encElem' hw _
theorem mk_nrm (hw : 1 ≤ w) (e : Ent w) : mkW (nrm e 0) = (decElem (nrm e)).isSome := by
  rw [dec_nrm hw]
  unfold nrm
  cases decElem e with
  | none =>
    simp only [encElem, mkW, Option.isSome_none]
    exact decide_eq_false fun h => ofNat1_ne hw h.symm
  | some kv => simp [encElem, mkW]
theorem runD_prune {c : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (mem : Mem w) :
    runD (PerfORAM.prune c) mem = runD c mem := by
  have hp : (PerfORAM.prune c).Deterministic := fun g hg => hc g (PerfORAM.mem_prune hg)
  have h1 : PerfORAM.RunD c mem = PMF.pure (runD c mem) :=
    PerfORAM.RunD_det _ _ _ fun t => run_eq_runD c hc t mem
  have h2 : PerfORAM.RunD (PerfORAM.prune c) mem = PMF.pure (runD (PerfORAM.prune c) mem) :=
    PerfORAM.RunD_det _ _ _ fun t => run_eq_runD _ hp t mem
  have h3 := PerfORAM.RunD_prune c mem
  rw [h1, h2] at h3
  have := (PMF.mem_support_pure_iff (runD c mem) (runD (PerfORAM.prune c) mem)).1
    (by rw [← h3]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  exact this
theorem cmpK_props (hC : PerfORAM.CompactStmt) (S W Q : ℕ) :
    (cmpK (w := w) hC S W Q).Deterministic ∧ (cmpK (w := w) hC S W Q).MaxArity 8 ∧
      (cmpK (w := w) hC S W Q).cost ≤ 2 * (2 ^ 1000 * 3 * S) ∧ CkPos.PosAr (cmpK (w := w) hC S W Q) ∧
      ∀ g ∈ cmpK (w := w) hC S W Q, ∀ i, (W ≤ g.addr i ∧ g.addr i < W + 3 * S) ∨
        (Q ≤ g.addr i ∧ g.addr i < Q + 2 ^ 1000 * 3 * S) := by
  unfold cmpK
  split_ifs with h
  · obtain ⟨hd, ha, hc, hadr, -⟩ :=
      Classical.choose_spec (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2)
    refine ⟨fun g hg => hd g (PerfORAM.mem_prune hg), fun g hg => ha g (PerfORAM.mem_prune hg),
      by rw [PerfORAM.prune_cost]; exact hc, fun g hg => ?_, fun g hg => hadr g (PerfORAM.mem_prune hg)⟩
    have := (List.mem_filter.1 hg).2
    simp only [ne_eq, decide_eq_true_eq] at this
    omega
  · exact ⟨det_nil, arity_nil 8, by simp [cost_nil], CkPos.pos_nil, fun g hg => by simp at hg⟩
theorem cmpK_run (hC : PerfORAM.CompactStmt) (S W Q : ℕ) (h : CmpH (w := w) S W Q) :
    ∃ σ : (Fin S → Bool) → Equiv.Perm (Fin S),
      (∀ x : Fin S → Rec w 3, OptCompact.IsTightCompaction (fun r => mkW (OptCompact.header (by norm_num) r)) x
        (x ∘ σ (fun i => mkW (OptCompact.header (by norm_num) (x i))))) ∧
      ∀ mem : Mem w, (∀ a, Q ≤ a → a < Q + 2 ^ 1000 * 3 * S → mem a = OblivRAM.Word.zero w) →
        runD (cmpK hC S W Q) mem = PerfORAM.writeRecs mem W (readRecs w 3 S W mem ∘
          σ (fun i => mkW (OptCompact.header (by norm_num) (readRecs w 3 S W mem i)))) := by
  have hs := Classical.choose_spec (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2)
  obtain ⟨hd, -, -, -, σ, hT, hr⟩ := hs
  refine ⟨σ, hT, fun mem hz => ?_⟩
  unfold cmpK
  rw [dif_pos h, runD_prune hd]
  obtain ⟨t⟩ := CircC.tapeNE (Classical.choose
    (PerfORAM.compact_place hC w 3 S W Q (by norm_num) (mkW (w := w)) h.1 h.2))
  rw [← run_eq_runD _ hd t mem]
  exact hr mem t hz
theorem cpA_length (W k : ℕ) : (cpA W k).length = k := by simp [cpA]
theorem runD_fill (lo len : ℕ) (mem : Mem w) :
    runD (PerfORAM.Circ.fillC lo len (OblivRAM.Word.zero w)) mem =
      fun a => if lo ≤ a ∧ a < lo + len then OblivRAM.Word.zero w else mem a := by
  obtain ⟨t⟩ := CircC.tapeNE (PerfORAM.Circ.fillC lo len (OblivRAM.Word.zero w))
  rw [← run_eq_runD _ (PerfORAM.Circ.fillC_det _ _ _) t mem]
  exact PerfORAM.Circ.run_fillC lo _ len t mem
theorem arr_get {m : Mem w} {d n : ℕ} {l : List (Ent w)} (h : arr m d n = l) (j : ℕ) (hj : j < n) :
    entAt m d j = l[j]'(by rw [← h, arr_length]; exact hj) := by
  have := List.getElem_of_eq h (by rw [arr_length]; exact hj)
  simpa [arr] using this
theorem gC_at (A : List ℕ) (W : ℕ) (mem : Mem w) (hA : ∀ b ∈ A, b + 3 ≤ W ∨ W + 3 * A.length ≤ b)
    (j : ℕ) (hj : j < A.length) : entAt (runD (gC A W) mem) W j = nrm (entAt mem (A.getD j 0) 0) := by
  rw [arr_get (gC_spec A W mem hA).2 j hj, List.getElem_map, List.getD_eq_getElem _ _ hj]
theorem cpA_getD (W k j : ℕ) (hj : j < k) : (cpA W k).getD j 0 = W + 3 * j := by
  rw [List.getD_eq_getElem _ _ (by rw [cpA_length]; exact hj)]; simp [cpA]
def PreC (Z : List (Elem w)) : Prop :=
  ∀ i j (hi : i < Z.length) (hj : j < Z.length), i ≤ j → (Z[j]).isSome → (Z[i]).isSome
def outI (Z : List (Elem w)) (nT : ℕ) : Fin nT → Elem w :=
  fun j => if h : j.val < Z.length then Z[j.val] else none
theorem pos_fillC (lo len : ℕ) : CkPos.PosAr (PerfORAM.Circ.fillC (W := OblivRAM.Word w) lo len (OblivRAM.Word.zero w)) := by
  intro g hg; simp only [PerfORAM.Circ.fillC, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg
  simp [PerfORAM.Circ.setGate]
theorem readArr_view (b Sp n : ℕ) (m : Mem w) (h : 3 * n ≤ Sp) :
    readArr n (view b Sp m) = readArrAt b n m := by
  funext j
  simp only [readArr, readArrAt, view]
  congr 1; funext c
  have := j.2; have := c.2
  rw [if_pos (by omega)]; congr 1; omega
end Headline.CircB
end
section
set_option autoImplicit false
namespace Headline.Exch
open Equiv
variable {α : Type}
def trP {A B R : ℕ} (θ : Perm (Fin A)) (h : ∀ i : Fin A, i.val < R ↔ (θ i).val < R) (hA : R ≤ A)
    (hB : R ≤ B) : Perm (Fin B) where
  toFun j := if hj : j.val < R then ⟨(θ ⟨j.val, by omega⟩).val, by
      have := (h ⟨j.val, by omega⟩).1 hj; have := j.2; omega⟩ else j
  invFun j := if hj : j.val < R then ⟨(θ.symm ⟨j.val, by omega⟩).val, by
      have h1 := h (θ.symm ⟨j.val, by omega⟩)
      rw [Equiv.apply_symm_apply] at h1
      have := h1.2 hj; have := j.2; omega⟩ else j
  left_inv j := by
    by_cases hj : j.val < R
    · have h1 : (θ ⟨j.val, by omega⟩).val < R := (h _).1 hj
      simp only [dif_pos hj, dif_pos h1]
      apply Fin.ext
      simp only
      have : (⟨(θ ⟨j.val, by omega⟩).val, by omega⟩ : Fin A) = θ ⟨j.val, by omega⟩ := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    · simp only [dif_neg hj]
  right_inv j := by
    by_cases hj : j.val < R
    · have h1 : (θ.symm ⟨j.val, by omega⟩).val < R := by
        have h2 := h (θ.symm ⟨j.val, by omega⟩)
        rw [Equiv.apply_symm_apply] at h2; exact h2.2 hj
      simp only [dif_pos hj, dif_pos h1]
      apply Fin.ext
      simp only
      have : (⟨(θ.symm ⟨j.val, by omega⟩).val, by omega⟩ : Fin A) = θ.symm ⟨j.val, by omega⟩ := Fin.ext rfl
      rw [this, Equiv.apply_symm_apply]
    · simp only [dif_neg hj]
theorem trP_val {A B R : ℕ} (θ : Perm (Fin A)) (h : ∀ i : Fin A, i.val < R ↔ (θ i).val < R) (hA : R ≤ A)
    (hB : R ≤ B) (j : Fin B) : (trP θ h hA hB j).val = if hj : j.val < R then (θ ⟨j.val, by omega⟩).val else j.val := by
  show (if hj : j.val < R then _ else j).val = _
  split_ifs <;> rfl
theorem trP_lt {A B R : ℕ} (θ : Perm (Fin A)) (h : ∀ i : Fin A, i.val < R ↔ (θ i).val < R) (hA : R ≤ A)
    (hB : R ≤ B) (j : Fin B) : j.val < R ↔ (trP θ h hA hB j).val < R := by
  rw [trP_val]
  split_ifs with hj
  · exact ⟨fun _ => (h _).1 hj, fun _ => hj⟩
  · exact Iff.rfl
theorem inv_lt {A R : ℕ} (θ : Perm (Fin A)) (h : ∀ i : Fin A, i.val < R ↔ (θ i).val < R) :
    ∀ i : Fin A, i.val < R ↔ (θ⁻¹ i).val < R := by
  intro i
  have := h (θ⁻¹ i)
  rw [show θ (θ⁻¹ i) = i from θ.apply_symm_apply i] at this
  exact this.symm
theorem fix_lt {T R : ℕ} (ρ : Perm (Fin T)) (hf : ∀ j : Fin T, R ≤ j.val → ρ j = j) :
    ∀ i : Fin T, i.val < R ↔ (ρ i).val < R := by
  intro i
  constructor
  · intro hi
    by_contra hc
    have h1 := hf (ρ i) (by omega)
    have h2 : ρ i = i := ρ.injective h1
    rw [h2] at hc; exact hc hi
  · intro hi
    by_contra hc
    rw [hf i (by omega)] at hi; exact hc hi
section marks
variable (mark : α → Bool)
theorem count_perm {S : ℕ} (x : Fin S → α) (π : Perm (Fin S)) :
    (Finset.univ.filter fun i => mark ((x ∘ π) i) = true).card =
      (Finset.univ.filter fun i => mark (x i) = true).card := by
  apply Finset.card_bij (fun i _ => π i)
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hi ⊢; exact hi
  · intro i _ j _ h; exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hj ⊢
    simpa using hj
theorem pre_iff {S R : ℕ} (y : Fin S → α)
    (ht : ∀ i j : Fin S, i ≤ j → mark (y j) = true → mark (y i) = true)
    (hc : (Finset.univ.filter fun i => mark (y i) = true).card = R) (j : Fin S) :
    mark (y j) = true ↔ j.val < R := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun i => mark (y i) = true := by
      intro i hi
      simp only [Finset.mem_Iic] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht i j hi hj
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic, hc] at this
    omega
  · intro hj
    by_contra hn
    have hsub : (Finset.univ.filter fun i => mark (y i) = true) ⊆ Finset.Iio j := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Iio]
      by_contra hij
      exact hn (ht j i (not_lt.1 hij) hi)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio, hc] at this
    omega
end marks
section exch
variable [DecidableEq α] (mark : α → Bool) (z : α) {S T : ℕ}
  (σc : (Fin S → Bool) → Perm (Fin S))
def cmpT (y : Fin S → α) : Fin T → α :=
  fun j => if h : j.val < S then y (σc (fun i => mark (y i)) ⟨j.val, h⟩) else z
abbrev Gs (u : Fin T → α) := {ρ : Perm (Fin T) // ∀ i, mark (u i) = false → ρ i = i}
instance instNonemptyGs (u : Fin T → α) : Nonempty (Gs mark u) := ⟨⟨1, fun _ _ => rfl⟩⟩
def gMul (u : Fin T → α) (ρ₀ : Gs mark u) : Gs mark u ≃ Gs mark u where
  toFun ρ := ⟨ρ₀.1 * ρ.1, fun i hi => by rw [Perm.mul_apply, ρ.2 i hi, ρ₀.2 i hi]⟩
  invFun ρ := ⟨ρ₀.1⁻¹ * ρ.1, fun i hi => by
    rw [Perm.mul_apply, ρ.2 i hi]
    have := ρ₀.2 i hi
    rw [Perm.inv_eq_iff_eq]; exact this.symm⟩
  left_inv ρ := by apply Subtype.ext; simp
  right_inv ρ := by apply Subtype.ext; simp
variable (x : Fin S → α)
  (hT : ∀ y : Fin S → α, ∀ i j : Fin S, i ≤ j → mark (y (σc (fun k => mark (y k)) j)) = true →
    mark (y (σc (fun k => mark (y k)) i)) = true)
  (hz : mark z = false) (hd : ∀ i, mark (x i) = false → x i = z)
include hT in
theorem mark_cmp (π : Perm (Fin S)) (j : Fin S) :
    mark ((x ∘ π) (σc (fun k => mark ((x ∘ π) k)) j)) = true ↔ j.val < nR mark x := by
  apply pre_iff mark (fun j => (x ∘ π) (σc (fun k => mark ((x ∘ π) k)) j)) (hT (x ∘ π))
  exact (count_perm mark (x ∘ π) (σc (fun k => mark ((x ∘ π) k)))).trans (count_perm mark x π)
theorem nR_le (hR : nR mark x ≤ T) : nR mark x ≤ S := by
  unfold nR
  exact (Finset.card_filter_le _ _).trans (by simp)
include hT hz hd in
theorem cmpT_mark (hR : nR mark x ≤ T) (j : Fin T) : mark (cmpT mark z σc x j) = true ↔ j.val < nR mark x := by
  unfold cmpT
  split_ifs with h
  · have := mark_cmp mark σc x hT 1 ⟨j.val, h⟩
    simpa using this
  · rw [hz]
    have := nR_le mark x hR
    constructor
    · intro h; cases h
    · intro h'; omega
def phi (h : Perm (Fin S)) (π : Perm (Fin S)) : Perm (Fin S) :=
  π * (σc (fun k => mark ((x ∘ π) k)) * (h * (σc (fun k => mark ((x ∘ π) k)))⁻¹))
include hT in
theorem phi_marks (h : Perm (Fin S)) (hh : ∀ i : Fin S, i.val < nR mark x ↔ (h i).val < nR mark x)
    (π : Perm (Fin S)) :
    (fun k => mark ((x ∘ phi mark σc x h π) k)) = fun k => mark ((x ∘ π) k) := by
  funext k
  have e : (x ∘ phi mark σc x h π) k = (x ∘ π) (σc (fun k => mark ((x ∘ π) k))
      (h ((σc (fun k => mark ((x ∘ π) k)))⁻¹ k))) := by
    simp only [phi, Function.comp, Perm.mul_apply]
  rw [e]
  have h1 := mark_cmp mark σc x hT π (h ((σc (fun k => mark ((x ∘ π) k)))⁻¹ k))
  have h2 := mark_cmp mark σc x hT π ((σc (fun k => mark ((x ∘ π) k)))⁻¹ k)
  rw [show (σc (fun k => mark ((x ∘ π) k))) ((σc (fun k => mark ((x ∘ π) k)))⁻¹ k) = k from
    Equiv.apply_symm_apply _ k] at h2
  have h3 := hh ((σc (fun k => mark ((x ∘ π) k)))⁻¹ k)
  apply Bool.eq_iff_iff.2
  rw [h1, ← h3, ← h2]
include hT in
theorem phi_phi (h : Perm (Fin S)) (hh : ∀ i : Fin S, i.val < nR mark x ↔ (h i).val < nR mark x)
    (π : Perm (Fin S)) : phi mark σc x h⁻¹ (phi mark σc x h π) = π := by
  have hm := phi_marks mark σc x hT h hh π
  unfold phi at hm ⊢
  rw [hm]
  simp [mul_assoc]
def phiE (h : Perm (Fin S)) (hh : ∀ i : Fin S, i.val < nR mark x ↔ (h i).val < nR mark x) :
    Perm (Fin S) ≃ Perm (Fin S) where
  toFun := phi mark σc x h
  invFun := phi mark σc x h⁻¹
  left_inv π := phi_phi mark σc x hT h hh π
  right_inv π := by
    have := phi_phi mark σc x hT h⁻¹ (inv_lt h hh) π
    rwa [inv_inv] at this
include hT hz hd in
theorem u0_fix (hR : nR mark x ≤ T) (ρ : Gs mark (cmpT (T := T) mark z σc x)) :
    ∀ j : Fin T, nR mark x ≤ j.val → ρ.1 j = j := by
  intro j hj
  apply ρ.2
  have := cmpT_mark mark z σc x hT hz hd hR j
  cases h : mark (cmpT mark z σc x j)
  · rfl
  · rw [h] at this; have := this.1 rfl; omega
include hT hz hd in
theorem inv_step (hR : nR mark x ≤ T) (ρ : Gs mark (cmpT (T := T) mark z σc x)) :
    (PMF.uniformOfFintype (Perm (Fin S))).map (fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π) ∘ ρ.1) =
      (PMF.uniformOfFintype (Perm (Fin S))).map (fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π)) := by
  have hf := u0_fix mark z σc x hT hz hd hR ρ
  have hρ := fix_lt ρ.1 hf
  have hRS := nR_le mark x hR
  set h : Perm (Fin S) := trP ρ.1 hρ hR hRS
  have hh : ∀ i : Fin S, i.val < nR mark x ↔ (h i).val < nR mark x := trP_lt ρ.1 hρ hR hRS
  have key : ∀ π, cmpT (T := T) mark z σc (x ∘ phiE mark σc x hT h hh π) = cmpT mark z σc (x ∘ π) ∘ ρ.1 := by
    intro π
    funext j
    have hm := phi_marks mark σc x hT h hh π
    have ev : ∀ i, (x ∘ ⇑(phi mark σc x h π)) (σc (fun k => mark ((x ∘ π) k)) i) =
        (x ∘ π) (σc (fun k => mark ((x ∘ π) k)) (h i)) := by
      intro i
      simp only [phi, Function.comp_apply, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    show cmpT (T := T) mark z σc (x ∘ phi mark σc x h π) j = cmpT mark z σc (x ∘ π) (ρ.1 j)
    unfold cmpT
    by_cases hjR : j.val < nR mark x
    · have h1 : (ρ.1 j).val < nR mark x := (hρ j).1 hjR
      rw [dif_pos (by omega), dif_pos (by omega), hm, ev]
      congr 2
      apply Fin.ext
      rw [trP_val, dif_pos hjR]
    · rw [hf j (by omega)]
      by_cases hjS : j.val < S
      · rw [dif_pos hjS, dif_pos hjS, hm, ev]
        have e : h ⟨j.val, hjS⟩ = ⟨j.val, hjS⟩ := by
          apply Fin.ext; rw [trP_val, dif_neg hjR]
        rw [e]
      · rw [dif_neg hjS, dif_neg hjS]
  rw [show (fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π) ∘ ρ.1) =
    (fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π)) ∘ phiE mark σc x hT h hh from
      funext fun π => (key π).symm]
  exact PerfORAM.map_uniform_equiv _ _
include hT hz hd in
theorem orbit (hR : nR mark x ≤ T) (π : Perm (Fin S)) :
    ∃ ρ : Gs mark (cmpT (T := T) mark z σc x), cmpT (T := T) mark z σc (x ∘ π) = cmpT mark z σc x ∘ ρ.1 := by
  have hRS := nR_le mark x hR
  set σ₀ := σc (fun k => mark (x k))
  set σ := σc (fun k => mark ((x ∘ π) k))
  set θ : Perm (Fin S) := σ₀⁻¹ * (π * σ)
  have h0 : ∀ j : Fin S, mark (x (σ₀ j)) = true ↔ j.val < nR mark x := by
    intro j; have := mark_cmp mark σc x hT 1 j; simpa using this
  have hθ : ∀ i : Fin S, i.val < nR mark x ↔ (θ i).val < nR mark x := by
    intro i
    rw [← mark_cmp mark σc x hT π i, ← h0]
    simp [θ, Function.comp]
    rfl
  have hcmp : ∀ j : Fin S, (x ∘ π) (σ j) = x (σ₀ (θ j)) := by
    intro j; simp [θ, Function.comp]
  refine ⟨⟨trP θ hθ hRS hR, fun i hi => ?_⟩, ?_⟩
  · apply Fin.ext
    rw [trP_val]
    have : ¬ i.val < nR mark x := by
      intro h'
      have := (cmpT_mark mark z σc x hT hz hd hR i).2 h'
      rw [hi] at this; cases this
    rw [dif_neg this]
  · funext j
    simp only [Function.comp]
    unfold cmpT
    by_cases hjR : j.val < nR mark x
    · have hv : (trP (B := T) θ hθ hRS hR j).val = (θ ⟨j.val, by omega⟩).val := by rw [trP_val, dif_pos hjR]
      rw [dif_pos (by omega), dif_pos (by rw [hv]; exact (θ _).2)]
      rw [hcmp]
      congr 2
      exact Fin.ext hv.symm
    · have hv : (trP (B := T) θ hθ hRS hR j) = j := by apply Fin.ext; rw [trP_val, dif_neg hjR]
      rw [hv]
      by_cases hjS : j.val < S
      · rw [dif_pos hjS, dif_pos hjS]
        have m1 : mark ((x ∘ π) (σ ⟨j.val, hjS⟩)) = false := by
          cases h : mark ((x ∘ π) (σ ⟨j.val, hjS⟩))
          · rfl
          · have := (mark_cmp mark σc x hT π _).1 h; exact absurd this hjR
        have m2 : mark (x (σ₀ ⟨j.val, hjS⟩)) = false := by
          cases h : mark (x (σ₀ ⟨j.val, hjS⟩))
          · rfl
          · have := (h0 _).1 h; exact absurd this hjR
        have e1 : (x ∘ π) (σ ⟨j.val, hjS⟩) = z := hd _ m1
        have e2 : x (σ₀ ⟨j.val, hjS⟩) = z := hd _ m2
        exact e1.trans e2.symm
      · rw [dif_neg hjS, dif_neg hjS]
include hT hz hd in
theorem exch (hR : nR mark x ≤ T) :
    (PMF.uniformOfFintype (Perm (Fin S))).map (fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π)) =
      (PMF.uniformOfFintype (Gs mark (cmpT (T := T) mark z σc x))).map
        (fun ρ => cmpT mark z σc x ∘ ρ.1) := by
  set u₀ := cmpT (T := T) mark z σc x
  set F := fun π : Perm (Fin S) => cmpT (T := T) mark z σc (x ∘ π)
  have hb : (PMF.uniformOfFintype (Perm (Fin S))).map F =
      (PMF.uniformOfFintype (Gs mark u₀)).bind fun ρ =>
        (PMF.uniformOfFintype (Perm (Fin S))).map (fun π => F π ∘ ρ.1) := by
    have : ∀ ρ : Gs mark u₀, (PMF.uniformOfFintype (Perm (Fin S))).map (fun π => F π ∘ ρ.1) =
        (PMF.uniformOfFintype (Perm (Fin S))).map F := fun ρ => inv_step mark z σc x hT hz hd hR ρ
    rw [show (fun ρ : Gs mark u₀ => (PMF.uniformOfFintype (Perm (Fin S))).map (fun π => F π ∘ ρ.1)) =
      fun _ => (PMF.uniformOfFintype (Perm (Fin S))).map F from funext this, PMF.bind_const]
  have hc : ∀ π : Perm (Fin S), ((PMF.uniformOfFintype (Gs mark u₀)).bind fun ρ =>
      PMF.pure (F π ∘ ρ.1)) = (PMF.uniformOfFintype (Gs mark u₀)).bind fun ρ => PMF.pure (u₀ ∘ ρ.1) := by
    intro π
    obtain ⟨ρ₀, hρ₀⟩ := orbit mark z σc x hT hz hd hR π
    have e : (fun ρ : Gs mark u₀ => PMF.pure (F π ∘ ρ.1)) =
        (fun ρ : Gs mark u₀ => PMF.pure (u₀ ∘ ρ.1)) ∘ gMul mark u₀ ρ₀ := by
      funext ρ
      simp only [Function.comp, gMul, Equiv.coe_fn_mk, F]
      rw [hρ₀]; rfl
    rw [e]
    exact PerfORAM.map_uniform_equiv (gMul mark u₀ ρ₀) (fun ρ : Gs mark u₀ => u₀ ∘ ρ.1)
  rw [hb]
  have e1 : (fun ρ : Gs mark u₀ => (PMF.uniformOfFintype (Perm (Fin S))).map (fun π => F π ∘ ρ.1)) =
      fun ρ => (PMF.uniformOfFintype (Perm (Fin S))).bind (fun π => PMF.pure (F π ∘ ρ.1)) := rfl
  rw [e1, PMF.bind_comm, show (fun π : Perm (Fin S) => (PMF.uniformOfFintype (Gs mark u₀)).bind fun ρ =>
      PMF.pure (F π ∘ ρ.1)) = fun _ => (PMF.uniformOfFintype (Gs mark u₀)).bind fun ρ =>
      PMF.pure (u₀ ∘ ρ.1) from funext hc, PMF.bind_const]
  rfl
end exch
end Headline.Exch
end
section
set_option autoImplicit false
namespace Headline.Shuf
open OblivCircuit PerfORAM PerfORAM.Circ Equiv
variable {w : ℕ}
theorem toReal_map {T β : Type} [Fintype T] [Nonempty T] (F : T → β) (y : β) :
    ((PMF.uniformOfFintype T).map F y).toReal = uprob (fun t => F t = y) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  unfold uprob
  simp only [ENNReal.toReal_natCast, div_eq_mul_inv]
  simp_rw [eq_comm (a := y)]
theorem map_eq_of_uprob {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (F : A → β) (G : B → β) (h : ∀ y, uprob (fun a => F a = y) = uprob (fun b => G b = y)) :
    (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype B).map G := by
  ext y
  have h1 := toReal_map F y
  have h2 := toReal_map G y
  rw [h y] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (h1.trans h2.symm)
theorem range_of_map_eq {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (F : A → β) (G : B → β) (h : (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype B).map G)
    (a : A) : ∃ b, G b = F a := by
  have : F a ∈ ((PMF.uniformOfFintype A).map F).support := by
    rw [PMF.support_map]; exact ⟨a, by simp, rfl⟩
  rw [h, PMF.support_map] at this
  obtain ⟨b, -, hb⟩ := this
  exact ⟨b, hb⟩
def zW (Q B : ℕ) (mem : ℕ → Word w) : ℕ → Word w :=
  fun a => if Q ≤ a ∧ a < Q + B then Word.zero w else mem a
theorem renP_run (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (t : (renP c0 (s * n) B S Q h).Tape) (mem : ℕ → Word w)
    (hz : ∀ a, Q ≤ a → a < Q + B → mem a = Word.zero w) (a : ℕ) (ha : ¬ (Q ≤ a ∧ a < Q + B)) :
    (renP c0 (s * n) B S Q h).run t mem a = writeRecs mem S (OptShuffle.output c0
      (tapeRen _ _ c0 (tapeRen _ _ (cmpC c0 (s * n)) t)) (readRecs w s n S mem)) a := by
  have hinj := placeMap_inj (s * n) B S Q h
  have hlt : ∀ g ∈ cmpC c0 (s * n), ∀ i, g.addr i < s * n + B := by
    intro g hg i; have := cmpC_addr_lt c0 (s * n) g hg i; omega
  unfold writeRecs
  by_cases hA : S ≤ a ∧ a < S + s * n
  · rw [dif_pos hA]
    obtain ⟨b, rfl⟩ : ∃ b, a = S + b := ⟨a - S, by omega⟩
    have hb : b < s * n := by omega
    have e1 := congrFun (run_renC_img (placeMap (s * n) B S Q) hinj (cmpC c0 (s * n)) t mem) b
    have hpb : placeMap (s * n) B S Q b = S + b := by simp [placeMap, hb]
    simp only [hpb] at e1
    unfold renP
    rw [e1, cmpC_spec c0 (s * n) (Word.zero w) _ _ (fun a h1 h2 => by
      apply hz
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega
      · simp only [placeMap]; rw [if_neg (by omega), if_pos (by omega)]; omega) b hb]
    have hview : (fun b => if b < s * n then mem (placeMap (s * n) B S Q b) else Word.zero w) =
        loadRecs (readRecs w s n S mem) := by
      rw [← readRecs_view_load hs]
      funext b; split_ifs with h
      · simp [placeMap, h, Nat.add_comm]
      · rfl
    rw [hview]
    unfold OptShuffle.output readRecs
    congr 1
    have := Nat.div_add_mod b s
    simp only [Nat.add_sub_cancel_left]; omega
  · rw [dif_neg hA]
    apply run_untouched
    intro g hg i heq
    simp only [renP, renC, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    have := hlt g' hg' i
    revert heq
    show placeMap _ _ _ _ (g'.addr i) ≠ a
    unfold placeMap; split_ifs <;> omega
theorem uniform_map_snd {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.snd = PMF.uniformOfFintype B := by
  have : (Prod.snd : A × B → B) = Prod.fst ∘ Equiv.prodComm A B := rfl
  rw [this, map_uniform_equiv, uniform_map_fst]
theorem map_prod {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → β) :
    (PMF.uniformOfFintype (A × B)).map F =
      (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map fun b => F (a, b) := by
  rw [uniform_prod_bind, PMF.map_bind]
  congr 1; funext a
  rw [PMF.map_comp]; rfl
theorem bind_prod {A B β : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → PMF β) :
    (PMF.uniformOfFintype (A × B)).bind F =
      (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).bind fun b => F (a, b) := by
  rw [uniform_prod_bind, PMF.bind_bind]
  congr 1; funext a
  rw [PMF.bind_map]; rfl
theorem readRecs_zW (s n S Q B : ℕ) (mem : ℕ → Word w) (h : S + s * n ≤ Q ∨ Q + B ≤ S) :
    readRecs w s n S (zW Q B mem) = readRecs w s n S mem := by
  funext i j
  simp only [readRecs, zW]
  have hi := i.2; have hj := j.2
  have : s * i.val + j.val < s * n := by
    calc s * i.val + j.val < s * i.val + s := by omega
      _ = s * (i.val + 1) := by ring
      _ ≤ s * n := Nat.mul_le_mul_left _ (by omega)
  rw [if_neg (by omega)]
theorem plc_law (c0 : Circuit (Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (mem : ℕ → Word w) :
    RunD (plc c0 (s * n) B S Q) mem = (PMF.uniformOfFintype c0.Tape).map
      (fun u => writeRecs (zW Q B mem) S (OptShuffle.output c0 u (readRecs w s n S mem))) := by
  unfold plc
  rw [dif_pos h, RunD_prune]
  set A := fillC Q B (Word.zero w)
  set Bc := renP c0 (s * n) B S Q h
  set G := fun u => writeRecs (zW Q B mem) S (OptShuffle.output c0 u (readRecs w s n S mem))
  let φ : (A ++ (Bc ++ A)).Tape ≃ A.Tape × (c0.Tape × A.Tape) :=
    (tapeAppend A (Bc ++ A)).trans ((Equiv.refl _).prodCongr ((tapeAppend Bc A).trans
      (((tapeRen _ _ (cmpC c0 (s * n))).trans (tapeRen _ _ c0)).prodCongr (Equiv.refl _))))
  have hrun : (fun t => Circuit.run (A ++ (Bc ++ A)) t mem) = (G ∘ Prod.fst ∘ Prod.snd) ∘ φ := by
    funext t
    rw [run_append, run_append, run_fillC, run_fillC]
    funext a
    simp only [Function.comp, G, φ, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_fst, Prod.map_snd, id]
    by_cases ha : Q ≤ a ∧ a < Q + B
    · rw [if_pos ha]
      unfold writeRecs
      rw [dif_neg (by omega)]
      simp only [zW]; rw [if_pos ha]
    · rw [if_neg ha]
      have := renP_run c0 s n B S Q hs hB h ((tapeAppend Bc A) (tapeAppend A (Bc ++ A) t).2).1 (zW Q B mem)
        (fun a h1 h2 => by simp only [zW]; rw [if_pos ⟨h1, h2⟩]) a ha
      rw [readRecs_zW s n S Q B mem h] at this
      exact this
  unfold RunD
  rw [hrun, map_uniform_equiv, ← PMF.map_comp, ← PMF.map_comp, uniform_map_snd, uniform_map_fst]
theorem plc_props (c0 : Circuit (Word w)) (m B S Q : ℕ) (hk : c0.MaxArity 8)
    (hm : c0.MaxSample (2 ^ w)) (hB : c0.cost ≤ B) :
    (plc c0 m B S Q).MaxArity 8 ∧ (plc c0 m B S Q).MaxSample (2 ^ w) ∧
      (plc c0 m B S Q).cost ≤ c0.cost + 2 * B ∧ OblivRAMLib.CkPos.PosAr (plc c0 m B S Q) ∧
      (∀ g ∈ plc c0 m B S Q, ∀ i, (S ≤ g.addr i ∧ g.addr i < S + m) ∨ (Q ≤ g.addr i ∧ g.addr i < Q + B)) ∧
      (plc c0 m B S Q).length ≤ c0.cost + 2 * B := by
  unfold plc
  split_ifs with h
  · set c1 := fillC Q B (Word.zero w) ++ (renP c0 m B S Q h ++ fillC Q B (Word.zero w))
    have hc1 : c1.cost = c0.cost + 2 * B := by
      simp only [c1, cost_append, fillC_cost, renP, renC_cost, cmpC_cost]; ring
    have hmem : ∀ g ∈ c1, (g ∈ fillC Q B (Word.zero w)) ∨ g ∈ renP c0 m B S Q h := by
      intro g hg
      simp only [c1, List.mem_append] at hg
      rcases hg with hg | hg | hg
      · exact Or.inl hg
      · exact Or.inr hg
      · exact Or.inl hg
    refine ⟨fun g hg => ?_, fun g hg => ?_, ?_, fun g hg => ?_, fun g hg i => ?_, ?_⟩
    · rcases hmem g (mem_prune hg) with hg | hg
      · exact (fillC_arity _ _ _ g hg).trans (by norm_num)
      · exact renC_arity (renC_arity hk _ _) _ _ g hg
    · rcases hmem g (mem_prune hg) with hg | hg
      · rw [fillC_det _ _ _ g hg]; exact Nat.one_le_two_pow
      · exact renC_sample (renC_sample hm _ _) _ _ g hg
    · rw [prune_cost, hc1]
    · have := (List.mem_filter.1 hg).2
      simp only [ne_eq, decide_eq_true_eq] at this
      omega
    · rcases hmem g (mem_prune hg) with hg | hg
      · right; exact fillC_addr _ _ _ g hg i
      · simp only [renP, renC, List.mem_map] at hg
        obtain ⟨g', hg', rfl⟩ := hg
        have := cmpC_addr_lt c0 m g' hg' i
        have e : (renGate g' (placeMap m B S Q) (placeMap_inj m B S Q h)).addr i =
            placeMap m B S Q (g'.addr i) := rfl
        rw [e]
        unfold placeMap
        split_ifs with h1 h2
        · left; omega
        · right; omega
        · exfalso; omega
    · rw [← hc1]; exact prune_length c1
  · refine ⟨fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [Circuit.cost],
      fun g hg => by simp at hg, fun g hg => by simp at hg, by simp⟩
section chain
open Headline.Exch
variable {R : Type} [DecidableEq R] (mark : R → Bool) (z : R) {k : ℕ} (ns : Fin k → ℕ) {T : ℕ}
  (σc : (Fin (∑ i, ns i) → Bool) → Perm (Fin (∑ i, ns i)))
  {Tm Tr : Type} [Fintype Tm] [Nonempty Tm] [Fintype Tr] [Nonempty Tr]
  (outM : Tm → (Fin (∑ i, ns i) → R) → (Fin (∑ i, ns i) → R)) (outR : Tr → (Fin T → R) → (Fin T → R))
  (x : Fin (∑ i, ns i) → R)
theorem chain
    (hT : ∀ y : Fin (∑ i, ns i) → R, ∀ i j : Fin (∑ i, ns i), i ≤ j →
      mark (y (σc (fun k => mark (y k)) j)) = true → mark (y (σc (fun k => mark (y k)) i)) = true)
    (hz : mark z = false) (hd : ∀ i, mark (x i) = false → x i = z) (hR : nR mark x ≤ T)
    (hM : (PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × Tm)).map
        (fun ω => outM ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1)) =
      (PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map (fun π : Perm (Fin (∑ i, ns i)) => x ∘ π))
    (hRd : (PMF.uniformOfFintype (Gs mark (cmpT (T := T) mark z σc x) × Tr)).map
        (fun ω => outR ω.2 (cmpT mark z σc x ∘ ω.1.1)) =
      (PMF.uniformOfFintype (Perm (Fin T))).map (fun π : Perm (Fin T) => cmpT mark z σc x ∘ π)) :
    ((PMF.uniformOfFintype ((i : Fin k) → Perm (Fin (ns i)))).bind fun πs =>
      (PMF.uniformOfFintype Tm).bind fun tm => (PMF.uniformOfFintype Tr).map fun tr =>
        outR tr (cmpT mark z σc (outM tm (x ∘ OptShuffle.multiBlockPerm ns πs)))) =
      (PMF.uniformOfFintype (Perm (Fin T))).map (fun π : Perm (Fin T) => cmpT mark z σc x ∘ π) := by
  set K : (Fin (∑ i, ns i) → R) → PMF (Fin T → R) := fun x₁ =>
    (PMF.uniformOfFintype Tr).map fun tr => outR tr (cmpT mark z σc x₁)
  set K' : (Fin T → R) → PMF (Fin T → R) := fun u => (PMF.uniformOfFintype Tr).map fun tr => outR tr u
  calc _ = (PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × Tm)).bind
          (fun ω => K (outM ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1))) := by
        rw [bind_prod]
    _ = ((PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × Tm)).map
          (fun ω => outM ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1))).bind K := by
        rw [PMF.bind_map]; rfl
    _ = ((PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map
          (fun π : Perm (Fin (∑ i, ns i)) => cmpT (T := T) mark z σc (x ∘ π))).bind K' := by
        rw [hM, PMF.bind_map, PMF.bind_map]; rfl
    _ = ((PMF.uniformOfFintype (Gs mark (cmpT (T := T) mark z σc x))).map
          (fun ρ => cmpT mark z σc x ∘ ρ.1)).bind K' := by
        rw [exch mark z σc x hT hz hd hR]
    _ = (PMF.uniformOfFintype (Gs mark (cmpT (T := T) mark z σc x) × Tr)).map
          (fun ω => outR ω.2 (cmpT mark z σc x ∘ ω.1.1)) := by
        rw [PMF.bind_map, map_prod]; rfl
    _ = _ := hRd
end chain
end Headline.Shuf
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
theorem orp0_spec (hO : PerfORAM.ORPStmt) (n : ℕ) (h : n < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), orp0 hO n = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * 3 * n * (Nat.clog 2 n + 1) ∧
      ∀ x : Fin n → Rec w 3, (PMF.uniformOfFintype c.Tape).map (fun t => OptShuffle.output c t x) =
        (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π) := by
  refine ⟨_, by unfold orp0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hO w 3 n (by norm_num) h)
  refine ⟨ha, hs, hc, fun x => Shuf.map_eq_of_uprob _ _ fun y => ?_⟩
  exact hp x y
theorem mul0_spec (hM : Shuf.MultiStmt) {k : ℕ} (ns : Fin k → ℕ) (h : ∑ i, ns i < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), mul0 hM ns = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * 3 * ∑ i : Fin k, (k - (i : ℕ)) * ns i ∧
      ∀ x : Fin (∑ i, ns i) → Rec w 3,
        (PMF.uniformOfFintype (((i : Fin k) → Perm (Fin (ns i))) × c.Tape)).map
          (fun ω => OptShuffle.output c ω.2 (x ∘ OptShuffle.multiBlockPerm ns ω.1)) =
        (PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map (fun π : Perm (Fin (∑ i, ns i)) => x ∘ π) := by
  refine ⟨_, by unfold mul0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hM w 3 k ns (by norm_num) h)
  exact ⟨ha, hs, hc, fun x => Shuf.map_eq_of_uprob _ _ fun y => hp x y⟩
def zR : Rec w 3 := fun _ => OblivRAM.Word.zero w
theorem mkR_zR (hw : 1 ≤ w) : mkR (zR (w := w)) = false := by
  unfold mkR mkW zR OptCompact.header
  exact decide_eq_false fun h => ofNat1_ne hw h.symm
theorem rd0_spec (hR : Shuf.RDStmt) (n : ℕ) (h : n < 2 ^ w) :
    ∃ c : Circuit (OblivRAM.Word w), rd0 hR n = c ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * 3 * n ∧
      ∀ x : Fin n → Rec w 3, (∀ i, mkR (x i) = false → x i = zR) →
        (PMF.uniformOfFintype (Exch.Gs mkR x × c.Tape)).map
          (fun ω => OptShuffle.output c ω.2 (x ∘ ω.1.1)) =
        (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π) := by
  refine ⟨_, by unfold rd0; rw [dif_pos h], ?_⟩
  obtain ⟨ha, hs, hc, hp⟩ := Classical.choose_spec (hR w 3 n (by norm_num) mkW h)
  exact ⟨ha, hs, hc, fun x hx => Shuf.map_eq_of_uprob _ _ fun y => hp zR x y hx⟩
section blocks
variable {k : ℕ} (ns : Fin k → ℕ) (bs : Fin k → ℕ)
theorem adrL_length : (adrL ns bs).length = ∑ i, ns i := by simp [adrL]
theorem adrL_getD (j : Fin (∑ i, ns i)) : (adrL ns bs).getD j 0 = adr ns bs j := by
  rw [List.getD_eq_getElem _ _ (by rw [adrL_length]; exact j.2)]
  simp [adrL]
def BDisj : Prop := ∀ i j : Fin k, i ≠ j → bs i + 3 * ns i ≤ bs j ∨ bs j + 3 * ns j ≤ bs i
theorem wB_aux (mem : Mem w) (y : (i : Fin k) → Fin (ns i) → Rec w 3) (hD : BDisj ns bs) :
    ∀ (l : List (Fin k)), l.Nodup →
      (∀ a, (∀ i ∈ l, a < bs i ∨ bs i + 3 * ns i ≤ a) →
        l.foldr (fun i m => PerfORAM.writeRecs m (bs i) (y i)) mem a = mem a) ∧
      ∀ i ∈ l, ∀ (r : Fin (ns i)) (c : Fin 3),
        l.foldr (fun i m => PerfORAM.writeRecs m (bs i) (y i)) mem (bs i + 3 * r + c) = y i r c := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨fun _ _ => rfl, fun i hi => by simp at hi⟩
  | cons j l ih =>
    intro hnd
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hnd
    obtain ⟨h1, h2⟩ := ih hl
    refine ⟨fun a ha => ?_, fun i hi r c => ?_⟩
    · simp only [List.foldr_cons]
      rw [PerfORAM.writeRecs_apply_out _ _ _ _ (ha j (by simp))]
      exact h1 a fun i hi => ha i (by simp [hi])
    · simp only [List.foldr_cons]
      rcases List.mem_cons.1 hi with rfl | hi
      · exact PerfORAM.writeRecs_apply_in _ _ _ r c
      · have hne : i ≠ j := fun e => hj (e ▸ hi)
        have hr := r.2; have hc := c.2
        have hout : bs i + 3 * ↑r + ↑c < bs j ∨ bs j + 3 * ns j ≤ bs i + 3 * ↑r + ↑c := by
          rcases hD i j hne with h | h
          · left; nlinarith
          · right; omega
        rw [PerfORAM.writeRecs_apply_out _ _ _ _ hout]
        exact h2 i hi r c
theorem wB_in (mem : Mem w) (y : (i : Fin k) → Fin (ns i) → Rec w 3) (hD : BDisj ns bs)
    (i : Fin k) (r : Fin (ns i)) (c : Fin 3) : wB ns bs mem y (bs i + 3 * r + c) = y i r c :=
  (wB_aux ns bs mem y hD _ (List.nodup_finRange k)).2 i (List.mem_finRange i) r c
theorem wB_out (mem : Mem w) (y : (i : Fin k) → Fin (ns i) → Rec w 3) (hD : BDisj ns bs)
    (a : ℕ) (ha : ∀ i, a < bs i ∨ bs i + 3 * ns i ≤ a) : wB ns bs mem y a = mem a :=
  (wB_aux ns bs mem y hD _ (List.nodup_finRange k)).1 a fun i _ => ha i
theorem cat_comp {α : Type} (y : (i : Fin k) → Fin (ns i) → α) (σs : (i : Fin k) → Perm (Fin (ns i))) :
    cat ns (fun i => y i ∘ σs i) = cat ns y ∘ OptShuffle.multiBlockPerm ns σs := by
  funext j
  simp only [cat, Function.comp, OptShuffle.multiBlockPerm, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl
end blocks
def nrmA {n : ℕ} (x : Fin n → Rec w 3) : Fin n → Rec w 3 := fun j => nrm (x j)
theorem nrmA_comp {n : ℕ} (x : Fin n → Rec w 3) (π : Perm (Fin n)) : nrmA (x ∘ π) = nrmA x ∘ π := rfl
theorem nrm_nrm (hw : 1 ≤ w) (e : Ent w) : nrm (nrm e) = nrm e := by
  unfold nrm; rw [CircA1.decElem_encElem' hw]
theorem mkR_nrm (hw : 1 ≤ w) (r : Rec w 3) : mkR (nrm r) = mkR r := by
  have h1 := mk_nrm hw r
  rw [dec_nrm hw] at h1
  show mkW (nrm r 0) = mkW (r 0)
  rw [h1]
  unfold mkW decElem
  by_cases h : r 0 = Word.ofNat w 1
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]
theorem nrm_dummy (hw : 1 ≤ w) (r : Rec w 3) (h : mkR (nrm r) = false) : nrm r = zR := by
  have h1 := mk_nrm hw r
  change mkW (nrm r 0) = false at h
  rw [h, dec_nrm hw] at h1
  unfold nrm
  cases hd : decElem r with
  | none => rfl
  | some kv => rw [hd] at h1; simp at h1
theorem RunD_detA {c c' : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (m : Mem w) :
    PerfORAM.RunD (c ++ c') m = PerfORAM.RunD c' (runD c m) := by
  rw [PerfORAM.RunD_append, PerfORAM.RunD_det c m (runD c m) (fun t => run_eq_runD c hc t m), PMF.pure_bind]
theorem RunD_detE {c : Circuit (OblivRAM.Word w)} (hc : c.Deterministic) (m : Mem w) :
    PerfORAM.RunD c m = PMF.pure (runD c m) :=
  PerfORAM.RunD_det c m (runD c m) (fun t => run_eq_runD c hc t m)
theorem RunD_plcA (c0 c' : Circuit (OblivRAM.Word w)) (s n B S Q : ℕ) (hs : 0 < s) (hB : c0.cost ≤ B)
    (h : S + s * n ≤ Q ∨ Q + B ≤ S) (m : Mem w) :
    PerfORAM.RunD (Shuf.plc c0 (s * n) B S Q ++ c') m = (PMF.uniformOfFintype c0.Tape).bind fun u =>
      PerfORAM.RunD c' (PerfORAM.writeRecs (Shuf.zW Q B m) S (OptShuffle.output c0 u (readRecs w s n S m))) := by
  rw [PerfORAM.RunD_append, Shuf.plc_law c0 s n B S Q hs hB h m, PMF.bind_map]; rfl
theorem det_zBlk_aux {k : ℕ} (bs rz : Fin k → ℕ) : ∀ l : List (Fin k),
    Circuit.Deterministic (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w) (bs i) (rz i)
      (OblivRAM.Word.zero w)) ∧
    ∀ m : Mem w, runD (l.flatMap fun i => PerfORAM.Circ.fillC (bs i) (rz i) (OblivRAM.Word.zero w)) m =
      fun a => if ∃ i ∈ l, bs i ≤ a ∧ a < bs i + rz i then OblivRAM.Word.zero w else m a := by
  intro l
  induction l with
  | nil => exact ⟨fun g hg => by simp at hg, fun m => by funext a; rw [if_neg (by simp)]; rfl⟩
  | cons j l ih =>
    refine ⟨?_, fun m => ?_⟩
    · rw [List.flatMap_cons]; exact det_append (PerfORAM.Circ.fillC_det _ _ _) ih.1
    · rw [List.flatMap_cons, runD_append, runD_fill, ih.2]
      funext a
      by_cases h1 : bs j ≤ a ∧ a < bs j + rz j
      · rw [if_pos (show ∃ i ∈ j :: l, bs i ≤ a ∧ a < bs i + rz i from ⟨j, List.mem_cons_self .., h1⟩)]
        split_ifs <;> rfl
      · rw [if_neg h1]
        congr 1
        apply propext
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, List.mem_cons_of_mem _ hi, h⟩
        · rintro ⟨i, hi, h⟩
          rcases List.mem_cons.1 hi with rfl | hi
          · exact absurd h h1
          · exact ⟨i, hi, h⟩
theorem det_zBlk {k : ℕ} (bs rz : Fin k → ℕ) : (zBlk (w := w) bs rz).Deterministic :=
  (det_zBlk_aux bs rz _).1
theorem runD_zBlk {k : ℕ} (bs rz : Fin k → ℕ) (m : Mem w) :
    runD (zBlk bs rz) m = fun a => if ∃ i, bs i ≤ a ∧ a < bs i + rz i then OblivRAM.Word.zero w else m a := by
  unfold zBlk
  rw [(det_zBlk_aux bs rz (List.finRange k)).2 m]
  funext a; simp
section circ
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
def gath (mem : Mem w) : Fin (Sz ns) → Rec w 3 := fun j => nrm (entAt mem (adr ns bs j) 0)
def clean (mem : Mem w) : Mem w := fun a =>
  if (Q ≤ a ∧ a < Q + Bq ns nT) ∨ (W ≤ a ∧ a < W + 3 * Sz ns) ∨ (tb ≤ a ∧ a < tb + tSp) ∨
      (∃ i, bs i ≤ a ∧ a < bs i + rz i) then OblivRAM.Word.zero w else mem a
variable {ns bs rz W Q tb tSp nT}
theorem B_le (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    Bo ns ≤ Bq ns nT ∧ Bm ns ≤ Bq ns nT ∧ Bc ns ≤ Bq ns nT ∧ Br nT ≤ Bq ns nT := by
  unfold Bq; omega
theorem adr_lt (j : Fin (∑ i, ns i)) :
    ∃ i, bs i ≤ adr ns bs j ∧ adr ns bs j + 3 ≤ bs i + 3 * ns i := by
  refine ⟨(finSigmaFinEquiv.symm j).1, ?_, ?_⟩
  · unfold adr; omega
  · unfold adr; have := (finSigmaFinEquiv.symm j).2.2; omega
theorem hA_gath (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∀ b ∈ adrL ns bs, b + 3 ≤ W ∨ W + 3 * (adrL ns bs).length ≤ b := by
  intro b hb
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  rw [adrL_length]
  obtain ⟨i, h1, h2⟩ := adr_lt (ns := ns) (bs := bs) j
  have := h.hrz i
  rcases h.hBW i with h3 | h3
  · left; omega
  · right; show W + 3 * Sz ns ≤ _; omega
theorem readRecs_gath (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w) :
    readRecs w 3 (Sz ns) W (runD (gC (adrL ns bs) W) mem) = gath ns bs mem := by
  funext j c
  have e := congrFun (gC_at (adrL ns bs) W mem (hA_gath h) j (by rw [adrL_length]; exact j.2)) c
  simp only [entAt] at e
  simp only [readRecs, gath]
  rw [show W + 3 * (j : ℕ) + (c : ℕ) = W + 3 * j + c from rfl, e, adrL_getD]
theorem readRecs_zgath (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w) :
    readRecs w 3 (Sz ns) W (runD (zBlk bs rz) (runD (gC (adrL ns bs) W) mem)) = gath ns bs mem := by
  rw [← readRecs_gath h mem, runD_zBlk]
  funext j c
  simp only [readRecs]
  have hj := j.2; have hc := c.2
  rw [if_neg]
  rintro ⟨i, h1, h2⟩
  rcases h.hBW i with h3 | h3 <;> omega
theorem rest_law (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∃ σc : (Fin (Sz ns) → Bool) → Perm (Fin (Sz ns)),
      (∀ y : Fin (Sz ns) → Rec w 3, ∀ i j : Fin (Sz ns), i ≤ j →
        mkR (y (σc (fun k => mkR (y k)) j)) = true → mkR (y (σc (fun k => mkR (y k)) i)) = true) ∧
      ∀ mem : Mem w, PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT) mem =
        (PMF.uniformOfFintype (mul0 hM ns).Tape).bind fun tm =>
          (PMF.uniformOfFintype (rd0 (w := w) hR nT).Tape).map fun tr =>
            PerfORAM.writeRecs (clean ns bs rz W Q tb tSp nT mem) tb
              (OptShuffle.output (rd0 hR nT) tr (Exch.cmpT (T := nT) mkR zR σc
                (nrmA (OptShuffle.output (mul0 hM ns) tm (gath ns bs mem))))) := by
  obtain ⟨σ, hT, hr⟩ := cmpK_run hC (Sz ns) W Q ⟨h.hS, by have := (B_le h).2.2.1; unfold Bc at this; rcases h.hWQ with h1 | h1 <;> [left; right] <;> omega⟩
  refine ⟨σ, fun y i j hij hj => (hT y).2 i j hij hj, fun mem => ?_⟩
  have hBl := B_le h
  have hcM : (mul0 (w := w) hM ns).cost ≤ Bm ns := by
    obtain ⟨c, hc, -, -, h1, -⟩ := mul0_spec (w := w) hM ns h.hS; rw [hc]; exact h1
  have hcR : (rd0 (w := w) hR nT).cost ≤ Br nT := by
    obtain ⟨c, hc, -, -, h1, -⟩ := rd0_spec (w := w) hR nT h.hnT; rw [hc]; exact h1
  have hWQm : W + 3 * Sz ns ≤ Q ∨ Q + Bm ns ≤ W := by rcases h.hWQ with h1 | h1 <;> [left; right] <;> omega
  have hTQr : tb + 3 * nT ≤ Q ∨ Q + Br nT ≤ tb := by
    have := h.hTs; rcases h.hQT with h1 | h1 <;> [right; left] <;> omega
  unfold rest
  rw [RunD_detA (det_gC _ _), RunD_detA (det_zBlk bs rz),
    RunD_plcA (mul0 hM ns) _ 3 (Sz ns) (Bm ns) W Q (by norm_num) hcM hWQm]
  refine congrArg (PMF.bind _) (funext fun tm => ?_)
  rw [RunD_detA (PerfORAM.Circ.fillC_det _ _ _), RunD_detA (cmpK_props hC _ _ _).1,
    RunD_detA (PerfORAM.Circ.fillC_det _ _ _), RunD_detA (det_gC _ _),
    RunD_plcA (rd0 hR nT) _ 3 nT (Br nT) tb Q (by norm_num) hcR hTQr]
  refine congrArg (PMF.bind _) (funext fun tr => ?_)
  rw [RunD_detE (det_append (PerfORAM.Circ.fillC_det _ _ _) (PerfORAM.Circ.fillC_det _ _ _))]
  refine congrArg PMF.pure ?_
  have hBl' := hBl
  obtain ⟨hBo, hBm, hBc, hBr⟩ := hBl'
  have hTs := h.hTs
  rw [readRecs_zgath h mem]
  set m1 := runD (gC (adrL ns bs) W) mem with hm1
  obtain ⟨hf1, -⟩ := gC_spec (adrL ns bs) W mem (hA_gath h)
  rw [adrL_length] at hf1
  set m1z := runD (zBlk bs rz) m1 with hm1z
  set y := OptShuffle.output (mul0 hM ns) tm (gath ns bs mem) with hy0
  set m2 := PerfORAM.writeRecs (Shuf.zW Q (Bm ns) m1z) W y with hm2
  rw [runD_fill Q (Bc ns)]
  set m3a : Mem w := fun a => if Q ≤ a ∧ a < Q + Bc ns then OblivRAM.Word.zero w else m2 a with hm3a
  have hy : readRecs w 3 (Sz ns) W m3a = y := by
    funext j c
    have hj := j.2; have hc := c.2
    have hlt : 3 * (j : ℕ) + c < 3 * Sz ns := by omega
    simp only [readRecs, m3a]
    rw [if_neg (by rcases h.hWQ with h1 | h1 <;> omega)]
    exact PerfORAM.writeRecs_apply_in _ _ _ j c
  rw [hr m3a (fun a h1 h2 => by simp only [m3a]; rw [if_pos ⟨h1, h2⟩]), hy]
  set σy := σ (fun i => mkW (OptCompact.header (by norm_num) (y i))) with hσy
  set m3 := PerfORAM.writeRecs m3a W (y ∘ σy) with hm3
  rw [runD_fill tb tSp]
  set m4a : Mem w := fun a => if tb ≤ a ∧ a < tb + tSp then OblivRAM.Word.zero w else m3 a with hm4a
  set kk := min nT (Sz ns) with hkk
  have hAk : ∀ b ∈ cpA W kk, b + 3 ≤ tb ∨ tb + 3 * (cpA W kk).length ≤ b := by
    intro b hb
    simp only [cpA, List.mem_map, List.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [cpA_length]
    have : kk ≤ Sz ns := min_le_right _ _
    have : kk ≤ nT := min_le_left _ _
    rcases h.hWT with h1 | h1 <;> omega
  obtain ⟨hf5, -⟩ := gC_spec (cpA W kk) tb m4a hAk
  rw [cpA_length] at hf5
  set m4 := runD (gC (cpA W kk) tb) m4a with hm4
  have hmk : (fun k => mkR (nrmA y k)) = fun i => mkW (OptCompact.header (by norm_num) (y i)) := by
    funext i; exact mkR_nrm h.hw (y i)
  have hu : readRecs w 3 nT tb m4 = Exch.cmpT mkR zR σ (nrmA y) := by
    funext j c
    have hj := j.2; have hc := c.2
    simp only [readRecs, Exch.cmpT]
    rw [hmk]
    by_cases hjS : (j : ℕ) < Sz ns
    · rw [dif_pos hjS]
      have hjk : (j : ℕ) < kk := lt_min hj hjS
      have e := congrFun (gC_at (cpA W kk) tb m4a hAk j (by rw [cpA_length]; exact hjk)) c
      simp only [entAt] at e
      rw [← hm4] at e
      rw [e, cpA_getD W kk _ hjk]
      simp only [nrmA, ← hσy]
      congr 1
      funext c'
      simp only [entAt, m4a]
      have hc' := c'.2
      rw [if_neg (by rcases h.hWT with h1 | h1 <;> omega)]
      simp only [m3]
      rw [show W + 3 * (j : ℕ) + 3 * 0 + (c' : ℕ) = W + 3 * j + c' by ring]
      exact PerfORAM.writeRecs_apply_in _ _ _ ⟨j, hjS⟩ c'
    · rw [dif_neg hjS]
      rw [hf5 _ (Or.inr (by have : kk ≤ Sz ns := min_le_right _ _; omega))]
      simp only [m4a]
      rw [if_pos (by omega)]
      rfl
  rw [hu, runD_append, runD_fill Q (Bq ns nT), runD_fill W (3 * Sz ns)]
  set v := OptShuffle.output (rd0 hR nT) tr (Exch.cmpT mkR zR σ (nrmA y)) with hv
  funext a
  beta_reduce
  by_cases hA : tb ≤ a ∧ a < tb + 3 * nT
  · obtain ⟨i, c, rfl⟩ := PerfORAM.region_cases (s := 3) (n := nT) tb a hA
    have hi := i.2; have hc := c.2
    have n2 : ¬ (W ≤ tb + 3 * (i : ℕ) + c ∧ tb + 3 * (i : ℕ) + c < W + 3 * Sz ns) := by
      rcases h.hWT with h1 | h1 <;> omega
    have n3 : ¬ (Q ≤ tb + 3 * (i : ℕ) + c ∧ tb + 3 * (i : ℕ) + c < Q + Bq ns nT) := by
      rcases h.hQT with h1 | h1 <;> omega
    rw [if_neg n2, if_neg n3, PerfORAM.writeRecs_apply_in, PerfORAM.writeRecs_apply_in]
  · have hout : a < tb ∨ tb + 3 * nT ≤ a := by omega
    rw [PerfORAM.writeRecs_apply_out (clean ns bs rz W Q tb tSp nT mem) tb _ a hout,
      PerfORAM.writeRecs_apply_out (Shuf.zW Q (Br nT) m4) tb _ a hout]
    unfold clean
    beta_reduce
    by_cases hW : W ≤ a ∧ a < W + 3 * Sz ns
    · rw [if_pos hW, if_pos (Or.inr (Or.inl hW))]
    rw [if_neg hW]
    by_cases hQ : Q ≤ a ∧ a < Q + Bq ns nT
    · rw [if_pos hQ, if_pos (Or.inl hQ)]
    rw [if_neg hQ]
    have nQr : ¬ (Q ≤ a ∧ a < Q + Br nT) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Br nT then OblivRAM.Word.zero w else m4 a) = _
    rw [if_neg nQr, hf5 a (by have : kk ≤ nT := min_le_left _ _; omega)]
    show (if tb ≤ a ∧ a < tb + tSp then OblivRAM.Word.zero w else m3 a) = _
    by_cases hT' : tb ≤ a ∧ a < tb + tSp
    · rw [if_pos hT', if_pos (Or.inr (Or.inr (Or.inl hT')))]
    rw [if_neg hT']
    have hWo : a < W ∨ W + 3 * Sz ns ≤ a := by omega
    rw [hm3, PerfORAM.writeRecs_apply_out _ _ _ _ hWo]
    have nQc : ¬ (Q ≤ a ∧ a < Q + Bc ns) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Bc ns then OblivRAM.Word.zero w else m2 a) = _
    rw [if_neg nQc, hm2, PerfORAM.writeRecs_apply_out _ _ _ _ hWo]
    have nQm : ¬ (Q ≤ a ∧ a < Q + Bm ns) := fun h' => hQ ⟨h'.1, by omega⟩
    show (if Q ≤ a ∧ a < Q + Bm ns then OblivRAM.Word.zero w else m1z a) = _
    rw [if_neg nQm, hm1z, runD_zBlk]
    beta_reduce
    by_cases hB : ∃ i, bs i ≤ a ∧ a < bs i + rz i
    · rw [if_pos hB, if_pos (Or.inr (Or.inr (Or.inr hB)))]
    rw [if_neg hB, if_neg (show ¬ ((Q ≤ a ∧ a < Q + Bq ns nT) ∨ (W ≤ a ∧ a < W + 3 * Sz ns) ∨
      (tb ≤ a ∧ a < tb + tSp) ∨ ∃ i, bs i ≤ a ∧ a < bs i + rz i) from fun h' => by
        rcases h' with h' | h' | h' | h'
        · exact hQ h'
        · exact hW h'
        · exact hT' h'
        · exact hB h')]
    exact hf1 a hWo
theorem upd_avg {k : ℕ} {ns : Fin (k + 1) → ℕ} {β : Type} (H : ((i : Fin (k + 1)) → Perm (Fin (ns i))) → PMF β) :
    ((PMF.uniformOfFintype ((i : Fin (k + 1)) → Perm (Fin (ns i)))).bind fun σs =>
      (PMF.uniformOfFintype (Perm (Fin (ns 0)))).bind fun π₀ => H (Function.update σs 0 π₀)) =
    (PMF.uniformOfFintype ((i : Fin (k + 1)) → Perm (Fin (ns i)))).bind H := by
  let e : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × Perm (Fin (ns 0)) ≃
      ((i : Fin (k + 1)) → Perm (Fin (ns i))) × Perm (Fin (ns 0)) :=
    { toFun := fun p => (Function.update p.1 0 p.2, p.1 0)
      invFun := fun p => (Function.update p.1 0 p.2, p.1 0)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Shuf.bind_prod (fun p : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × Perm (Fin (ns 0)) =>
    H (Function.update p.1 0 p.2))]
  rw [show (fun p : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × Perm (Fin (ns 0)) =>
    H (Function.update p.1 0 p.2)) = H ∘ (Prod.fst ∘ e) from rfl, ← PMF.bind_map,
    PerfORAM.map_uniform_equiv, PerfORAM.uniform_map_fst]
theorem mulL_avg {n : ℕ} {β : Type} (σ₀ : Perm (Fin n)) (H : Perm (Fin n) → PMF β) :
    ((PMF.uniformOfFintype (Perm (Fin n))).bind fun π => H (σ₀ * π)) =
      (PMF.uniformOfFintype (Perm (Fin n))).bind H := by
  rw [show (fun π => H (σ₀ * π)) = H ∘ (Equiv.mulLeft σ₀) from rfl, ← PMF.bind_map,
    show ⇑(Equiv.mulLeft σ₀) = id ∘ ⇑(Equiv.mulLeft σ₀) from rfl, PerfORAM.map_uniform_equiv, PMF.map_id]
section law
variable {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
theorem wB_upd (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3) (v : Fin (ns 0) → Rec w 3) :
    PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem y)) (bs 0) v =
      Shuf.zW Q (Bo ns) (wB ns bs mem (Function.update y 0 v)) := by
  have hD : BDisj ns bs := fun i j hij => by
    have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
  have hBo := (B_le h).1
  funext a
  by_cases h0 : bs 0 ≤ a ∧ a < bs 0 + 3 * ns 0
  · obtain ⟨r, c, rfl⟩ := PerfORAM.region_cases (s := 3) (n := ns 0) (bs 0) a h0
    have hr := r.2; have hc := c.2; have := h.hrz 0
    rw [PerfORAM.writeRecs_apply_in]
    simp only [Shuf.zW]
    rw [if_neg (by rcases h.hBQ 0 with h1 | h1 <;> omega), wB_in ns bs mem _ hD 0 r c]
    simp
  · rw [PerfORAM.writeRecs_apply_out _ _ _ _ (by omega)]
    simp only [Shuf.zW]
    split_ifs with hq
    · rfl
    · by_cases hb : ∃ i, bs i ≤ a ∧ a < bs i + 3 * ns i
      · obtain ⟨i, hi1, hi2⟩ := hb
        have hi0 : i ≠ 0 := by rintro rfl; exact h0 ⟨hi1, hi2⟩
        obtain ⟨r, c, rfl⟩ := PerfORAM.region_cases (s := 3) (n := ns i) (bs i) a ⟨hi1, hi2⟩
        rw [wB_in ns bs mem _ hD i r c, wB_in ns bs mem _ hD i r c, Function.update_of_ne hi0]
      · push_neg at hb
        have hb' : ∀ i, a < bs i ∨ bs i + 3 * ns i ≤ a := fun i => by
          by_cases h1 : bs i ≤ a
          · exact Or.inr (hb i h1)
          · exact Or.inl (by omega)
        rw [wB_out ns bs mem _ hD a hb', wB_out ns bs mem _ hD a hb']
theorem gath_wB (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3) :
    gath ns bs (Shuf.zW Q (Bo ns) (wB ns bs mem y)) = cat ns (fun i r => nrm (y i r)) := by
  have hD : BDisj ns bs := fun i j hij => by
    have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
  have hBo := (B_le h).1
  have e1 : ∀ (i : Fin (k + 1)) (r : Fin (ns i)) (c : Fin 3),
      Shuf.zW Q (Bo ns) (wB ns bs mem y) (bs i + 3 * r + 3 * 0 + c) = y i r c := by
    intro i r c
    have hr := r.2; have hc := c.2; have := h.hrz i
    unfold Shuf.zW
    rw [if_neg (by rcases h.hBQ i with h1 | h1 <;> omega)]
    rw [show bs i + 3 * (r : ℕ) + 3 * 0 + (c : ℕ) = bs i + 3 * r + c by ring]
    exact wB_in ns bs mem y hD i r c
  funext j
  simp only [gath, cat]
  congr 1
  funext c
  exact e1 _ _ c
theorem clean_wB (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3) :
    clean ns bs rz W Q tb tSp nT (Shuf.zW Q (Bo ns) (wB ns bs mem y)) = clean ns bs rz W Q tb tSp nT mem := by
  have hD : BDisj ns bs := fun i j hij => by
    have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
  have hBo := (B_le h).1
  funext a
  unfold clean
  split_ifs with hc
  · rfl
  · push_neg at hc
    simp only [Shuf.zW]
    rw [if_neg (fun h' => by have := hc.1; omega)]
    apply wB_out ns bs mem y hD a
    intro i
    have hci := hc.2.2.2 i; have hri := h.hrz i
    by_cases h1 : bs i ≤ a
    · exact Or.inr (by have := hci h1; omega)
    · exact Or.inl (by omega)
theorem upd_comp (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3) (σs : (i : Fin (k + 1)) → Perm (Fin (ns i)))
    (π : Perm (Fin (ns 0))) :
    Function.update (fun i => y i ∘ σs i) 0 ((y 0 ∘ σs 0) ∘ π) =
      fun i => y i ∘ Function.update σs 0 (σs 0 * π) i := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [Function.comp_assoc]
  · simp [Function.update_of_ne hi]
end law
end circ
end Headline.CircBS
namespace Headline.CircBS
open OblivCircuit OptCompactLib Headline.CircB
variable {w : ℕ}
def OkC (c : Circuit (OblivRAM.Word w)) : Prop :=
  c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ OblivRAMLib.CkPos.PosAr c
theorem okC_append {c₁ c₂ : Circuit (OblivRAM.Word w)} (h₁ : OkC c₁) (h₂ : OkC c₂) : OkC (c₁ ++ c₂) :=
  ⟨fun g hg => (List.mem_append.1 hg).elim (h₁.1 g) (h₂.1 g),
    fun g hg => (List.mem_append.1 hg).elim (h₁.2.1 g) (h₂.2.1 g),
    OblivRAMLib.CkPos.pos_append h₁.2.2 h₂.2.2⟩
theorem okC_det {c : Circuit (OblivRAM.Word w)} (hd : c.Deterministic) (ha : c.MaxArity 8)
    (hp : OblivRAMLib.CkPos.PosAr c) : OkC c :=
  ⟨ha, fun g hg => by rw [hd g hg]; exact Nat.one_le_two_pow, hp⟩
theorem okC_fill (lo len : ℕ) : OkC (PerfORAM.Circ.fillC (W := OblivRAM.Word w) lo len (OblivRAM.Word.zero w)) :=
  okC_det (PerfORAM.Circ.fillC_det _ _ _) (fun g hg => (PerfORAM.Circ.fillC_arity _ _ _ g hg).trans (by norm_num))
    (pos_fillC _ _)
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem okC_gC (A : List ℕ) (W : ℕ) : OkC (gC (w := w) A W) :=
  okC_det (det_gC _ _) (arity_gC _ _) (OblivRAMLib.CkPos.pos_passC _)
theorem okC_zBlk {k : ℕ} (bs rz : Fin k → ℕ) : OkC (zBlk (w := w) bs rz) ∧
    (zBlk (w := w) bs rz).cost = ∑ i, rz i := by
  have : ∀ l : List (Fin k), OkC (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w) (bs i) (rz i)
      (OblivRAM.Word.zero w)) ∧ Circuit.cost (l.flatMap fun i => PerfORAM.Circ.fillC (W := OblivRAM.Word w)
        (bs i) (rz i) (OblivRAM.Word.zero w)) = (l.map rz).sum := by
    intro l
    induction l with
    | nil => exact ⟨⟨fun g hg => by simp at hg, fun g hg => by simp at hg, fun g hg => by simp at hg⟩, rfl⟩
    | cons j l ih =>
      rw [List.flatMap_cons]
      refine ⟨okC_append (okC_fill _ _) ih.1, ?_⟩
      rw [PerfORAM.Circ.cost_append, PerfORAM.Circ.fillC_cost, ih.2]; simp
  refine ⟨(this _).1, ?_⟩
  unfold zBlk; rw [(this _).2, Fin.sum_univ_def]
section cost
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} (ns bs rz : Fin (k + 1) → ℕ) (W Q tb tSp nT : ℕ)
def costS : ℕ := 3 * Bo ns + 12 * Sz ns + 3 * Bm ns + 3 * Bc ns + tSp + 12 * nT + 3 * Br nT + Bq ns nT +
  3 * Sz ns + ∑ i, rz i
theorem cBs_props (hS : Sz ns < 2 ^ w) (hnT : nT < 2 ^ w) :
    OkC (w := w) (cBs hO hM hC hR ns bs rz W Q tb tSp nT) ∧
      (cBs (w := w) hO hM hC hR ns bs rz W Q tb tSp nT).cost ≤ costS ns rz tSp nT := by
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) hS
  obtain ⟨cO, hcO, aO, sO, kO, -⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, aM, sM, kM, -⟩ := mul0_spec (w := w) hM ns hS
  obtain ⟨cR, hcR, aR, sR, kR, -⟩ := rd0_spec (w := w) hR nT hnT
  obtain ⟨pO1, pO2, pO3, pO4, -, -⟩ := Shuf.plc_props cO (3 * ns 0) (Bo ns) (bs 0) Q aO sO kO
  obtain ⟨pM1, pM2, pM3, pM4, -, -⟩ := Shuf.plc_props cM (3 * Sz ns) (Bm ns) W Q aM sM kM
  obtain ⟨pR1, pR2, pR3, pR4, -, -⟩ := Shuf.plc_props cR (3 * nT) (Br nT) tb Q aR sR kR
  obtain ⟨cd, ca, cc, cp, -⟩ := cmpK_props (w := w) hC (Sz ns) W Q
  obtain ⟨zok, zc⟩ := okC_zBlk (w := w) bs rz
  unfold cBs rest
  rw [hcO, hcM, hcR]
  refine ⟨?_, ?_⟩
  · exact okC_append ⟨pO1, pO2, pO4⟩ (okC_append (okC_gC _ _) (okC_append zok (okC_append ⟨pM1, pM2, pM4⟩
      (okC_append (okC_fill _ _) (okC_append (okC_det cd ca cp) (okC_append (okC_fill _ _)
      (okC_append (okC_gC _ _) (okC_append ⟨pR1, pR2, pR4⟩ (okC_append (okC_fill _ _)
      (okC_fill _ _))))))))))
  · simp only [PerfORAM.Circ.cost_append, PerfORAM.Circ.fillC_cost, zc]
    have h1 := cost_gC (w := w) (adrL ns bs) W
    rw [adrL_length] at h1
    have h3 := cost_gC (w := w) (cpA W (min nT (Sz ns))) tb
    rw [cpA_length] at h3
    have : min nT (Sz ns) ≤ nT := min_le_left _ _
    have cc' : (cmpK hC (Sz ns) W Q).cost ≤ 2 * Bc ns := cc
    have eO : cO.cost ≤ Bo ns := kO
    have eM : cM.cost ≤ Bm ns := kM
    have eR : cR.cost ≤ Br nT := kR
    have h1' : (gC (w := w) (adrL ns bs) W).cost ≤ 12 * Sz ns := h1
    unfold costS
    clear cc kO kM kR h1
    omega
end cost
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
theorem univ_sig {k : ℕ} (ns : Fin k → ℕ) :
    (Finset.univ : Finset ((i : Fin k) × Fin (ns i))).val =
      Multiset.sigma Finset.univ.val (fun i => (Finset.univ : Finset (Fin (ns i))).val) := by
  rw [← Finset.univ_sigma_univ]; rfl
theorem cat_perm {k : ℕ} (ns : Fin k → ℕ) (Y : (i : Fin k) → Fin (ns i) → Elem w) :
    (List.ofFn (cat ns Y)).Perm (flatS (List.ofFn fun i => (⟨ns i, Y i⟩ : Σ n, Fin n → Elem w))) := by
  rw [← Multiset.coe_eq_coe, flatS, ← Multiset.coe_bind, ← Fin.univ_val_map, ← Fin.univ_val_map]
  simp only [← Fin.univ_val_map]
  have e : cat ns Y = (fun s : (i : Fin k) × Fin (ns i) => Y s.1 s.2) ∘ finSigmaFinEquiv.symm := rfl
  rw [e, ← Multiset.map_map, Multiset.map_univ_val_equiv, univ_sig, Multiset.sigma, Multiset.map_bind,
    Multiset.bind_map]
  congr 1; funext i
  rw [Multiset.map_map]; rfl
theorem load_of_perm (Z : List (Elem w)) (As : List (Σ n, Fin n → Elem w)) (nT : ℕ)
    (hZ : Z.Perm (flatS As)) (hpre : PreC Z) (hok : SrcOk As nT) :
    DistinctKeys (outI Z nT) ∧ ∀ k : OblivRAM.Word w, findKey (outI Z nT) k = nwFind k As := by
  have hD : SrcD As := ⟨hok.1, hok.2.1⟩
  have hc : Z.countP (fun o => o.isSome) ≤ nT := by
    rw [hZ.countP_eq, flatS_count]; exact hok.2.2
  have hnd : (Z.filterMap kOf).Nodup := ((hZ.filterMap kOf).nodup_iff).2 (flatS_nodup As hD)
  have hmem : ∀ kv, (∃ j, outI Z nT j = some kv) ↔ some kv ∈ flatS As := by
    intro kv; rw [← hZ.mem_iff]; constructor
    · rintro ⟨j, hj⟩
      unfold outI at hj
      split_ifs at hj with h
      rw [← hj]; exact List.getElem_mem _
    · intro hm
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
      have hlt := pre_lt Z nT hpre hc j hj (by rw [e]; rfl)
      exact ⟨⟨j, hlt⟩, by simp only [outI]; rw [dif_pos hj, e]⟩
  have hDI : DistinctKeys (outI Z nT) := by
    intro i j k v v' hi hj
    unfold outI at hi hj
    split_ifs at hi hj with h1 h2
    exact Fin.ext (nd_pos (b := k) kOf Z hnd i j h1 h2 (by simp [kOf, hi]) (by simp [kOf, hj]))
  refine ⟨hDI, fun k => Option.ext fun v => ?_⟩
  rw [findKey_iff _ hDI, nwFind_iff k v As hD]
  constructor
  · rintro ⟨i, hi⟩
    exact (mem_flatS As _).1 ((hmem _).1 ⟨i, hi⟩)
  · rintro ⟨B, hB, j, hj⟩
    exact (hmem _).2 ((mem_flatS As _).2 ⟨B, hB, j, hj⟩)
theorem dk_comp {n : ℕ} (J : Fin n → Elem w) (π : Perm (Fin n)) (h : DistinctKeys J) :
    DistinctKeys (J ∘ π) := fun i j k v v' hi hj => π.injective (h _ _ k v v' hi hj)
theorem findKey_comp {n : ℕ} (J : Fin n → Elem w) (π : Perm (Fin n)) (h : DistinctKeys J) (k : OblivRAM.Word w) :
    findKey (J ∘ π) k = findKey J k := by
  have h' := dk_comp J π h
  cases e : findKey J k with
  | none =>
    rw [findKey_none_iff] at e ⊢
    exact fun i v hi => e (π i) v hi
  | some v =>
    obtain ⟨i, hi⟩ := (findKey_iff J h k v).1 e
    exact (findKey_iff _ h' k v).2 ⟨π.symm i, by simp [hi]⟩
theorem out_perm {A : Type} [Fintype A] [Nonempty A] {n : ℕ} (F : A → Fin n → Rec w 3) (x : Fin n → Rec w 3)
    (h : (PMF.uniformOfFintype A).map F = (PMF.uniformOfFintype (Perm (Fin n))).map (fun π : Perm (Fin n) => x ∘ π))
    (a : A) : ∃ π : Perm (Fin n), F a = x ∘ π := by
  obtain ⟨π, hπ⟩ := Shuf.range_of_map_eq F (fun π : Perm (Fin n) => x ∘ π) h a
  exact ⟨π, hπ.symm⟩
theorem enc_nrm (hw : 1 ≤ w) (r : Rec w 3) : encElem (decElem (nrm r)) = nrm r := by
  unfold nrm; rw [CircA1.decElem_encElem' hw]
theorem zR_enc : (zR : Rec w 3) = encElem none := rfl
theorem dec_zR (hw : 1 ≤ w) : decElem (zR : Rec w 3) = none := by
  rw [zR_enc, CircA1.decElem_encElem' hw]
theorem mkR_dec (hw : 1 ≤ w) (r : Rec w 3) : mkR (nrm r) = (decElem (nrm r)).isSome :=
  mk_nrm hw r
section load
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
noncomputable def srcB (ns bs : Fin (k + 1) → ℕ) (mem : Mem w) : List (Σ n, Fin n → Elem w) :=
  List.ofFn fun i => (⟨ns i, readArrAt (bs i) (ns i) mem⟩ : Σ n, Fin n → Elem w)
theorem cBs_load (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (t : Circuit.Tape (cBs hO hM hC hR ns bs rz W Q tb tSp nT))
    (hok : SrcOk (srcB ns bs mem) nT) :
    ∃ I : Fin nT → Elem w, view tb tSp (Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem) = loadArr I ∧
      DistinctKeys I ∧ ∀ k : OblivRAM.Word w, findKey I k = nwFind k (srcB ns bs mem) := by
  have hw := h.hw
  obtain ⟨σc, hT, hrest⟩ := rest_law hM hC hR h
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) h.hS
  obtain ⟨cO, hcO, -, -, hcostO, hlawO⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, -, -, -, hlawM⟩ := mul0_spec (w := w) hM ns h.hS
  obtain ⟨cR, hcR, -, -, -, hlawR⟩ := rd0_spec (w := w) hR nT h.hnT
  rw [hcM, hcR] at hrest
  have hBo : Bo ns ≤ Bq ns nT := (B_le h).1
  have hO0 : bs 0 + 3 * ns 0 ≤ Q ∨ Q + Bo ns ≤ bs 0 := by
    have := h.hrz 0; rcases h.hBQ 0 with h1 | h1 <;> [left; right] <;> omega
  have hsup : Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem ∈
      (PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) mem).support := by
    unfold PerfORAM.RunD; rw [PMF.support_map]; exact ⟨t, by simp, rfl⟩
  set out := Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem with hout
  clear_value out
  have hlaw : PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) mem =
      (PMF.uniformOfFintype cO.Tape).bind fun u => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
        (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) mem) (bs 0)
          (OptShuffle.output cO u (readRecs w 3 (ns 0) (bs 0) mem))) := by
    unfold cBs; rw [hcO, RunD_plcA cO _ 3 (ns 0) (Bo ns) (bs 0) Q (by norm_num) hcostO hO0]
  rw [hlaw, PMF.mem_support_bind_iff] at hsup
  obtain ⟨u, -, hsup⟩ := hsup
  set x0 := readRecs w 3 (ns 0) (bs 0) mem with hx0
  obtain ⟨π0, hπ0⟩ := out_perm (fun u => OptShuffle.output cO u x0) x0 (hlawO x0) u
  rw [hπ0] at hsup
  set m' := PerfORAM.writeRecs (Shuf.zW Q (Bo ns) mem) (bs 0) (x0 ∘ π0) with hm'
  rw [hrest, PMF.mem_support_bind_iff] at hsup
  obtain ⟨tm, -, hsup⟩ := hsup
  rw [PMF.support_map] at hsup
  obtain ⟨tr, -, hsup⟩ := hsup
  set g := gath ns bs m' with hg
  let e1 := OptShuffle.multiBlockPerm ns (fun _ => (1 : Perm (Fin _)))
  obtain ⟨π1, hπ1⟩ := out_perm (fun ω : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × cM.Tape =>
      OptShuffle.output cM ω.2 ((g ∘ e1.symm) ∘ OptShuffle.multiBlockPerm ns ω.1)) (g ∘ e1.symm)
    (hlawM (g ∘ e1.symm)) ((fun _ => 1), tm)
  have hg1 : (g ∘ ⇑e1.symm) ∘ ⇑(OptShuffle.multiBlockPerm ns (fun _ => (1 : Perm (Fin _)))) = g := by
    funext j; simp [e1]
  simp only [hg1] at hπ1
  set y := nrmA (OptShuffle.output cM tm g) with hy
  set mk := fun j => mkR (y j) with hmk
  set xc : Fin nT → Rec w 3 := Exch.cmpT mkR zR σc y with hxc
  have hxcz : ∀ i, mkR (xc i) = false → xc i = zR := by
    intro i hi
    simp only [hxc, Exch.cmpT] at hi ⊢
    split_ifs at hi ⊢ with h1
    · simp only [hy, nrmA] at hi ⊢; exact nrm_dummy hw _ (by rw [mkR_nrm hw] at hi ⊢; exact hi)
    · rfl
  obtain ⟨π2, hπ2⟩ := out_perm (fun ω : Exch.Gs mkR xc × cR.Tape => OptShuffle.output cR ω.2 (xc ∘ ω.1.1)) xc
    (hlawR xc hxcz) (⟨1, fun _ _ => rfl⟩, tr)
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hπ2
  beta_reduce at hsup
  rw [hπ2] at hsup
  subst hsup
  set Z : List (Elem w) := List.ofFn fun j => decElem (y (σc mk j)) with hZ
  have hy_enc : ∀ j, encElem (decElem (y j)) = y j := fun j => by simp only [hy, nrmA]; exact enc_nrm hw _
  have hxc_dec : (fun j => decElem (xc j)) = outI Z nT := by
    funext j
    simp only [hxc, Exch.cmpT, outI, hZ, List.length_ofFn]
    split_ifs with h1
    · simp [hmk]
    · exact dec_zR hw
  refine ⟨outI Z nT ∘ π2, ?_, ?_⟩
  ·
    funext a
    unfold view loadArr
    by_cases ha : a < 3 * nT
    · have hTs := h.hTs
      rw [if_pos (by omega), dif_pos ha]
      have e : tb + a = tb + 3 * (a / 3 : ℕ) + (a % 3 : ℕ) := by omega
      rw [e, PerfORAM.writeRecs_apply_in (s := 3) (n := nT) _ tb (xc ∘ π2) ⟨a / 3, by omega⟩
        ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩]
      simp only [Function.comp_apply]
      rw [← hxc_dec]
      show _ = encElem (decElem (xc (π2 ⟨a / 3, _⟩))) ⟨a % 3, _⟩
      congr 1
      simp only [hxc, Exch.cmpT]
      split_ifs with h1
      · exact congrFun (hy_enc _).symm _
      · rw [dec_zR hw]; rfl
    · rw [dif_neg ha]
      split_ifs with hb
      · rw [PerfORAM.writeRecs_apply_out _ _ _ _ (Or.inr (by omega))]
        unfold clean; rw [if_pos (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      · rfl
  set σs : (i : Fin (k + 1)) → Perm (Fin (ns i)) := Function.update (fun _ => 1) 0 π0 with hσs
  have hs0 : σs 0 = π0 := by rw [hσs]; exact Function.update_self _ _ _
  have hsi : ∀ i, i ≠ 0 → σs i = 1 := fun i hi => by rw [hσs]; exact Function.update_of_ne hi _ _
  have hY' : ∀ (i : Fin (k + 1)) (r : Fin (ns i)),
      readArrAt (bs i) (ns i) m' r = readArrAt (bs i) (ns i) mem (σs i r) := by
    intro i r
    have hD : BDisj ns bs := fun i j hij => by
      have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
    simp only [readArrAt]
    congr 1; funext c
    have hr := r.2; have hc := c.2; have hri := h.hrz i
    by_cases hi : i = 0
    · subst hi
      rw [hs0, hm']
      rw [PerfORAM.writeRecs_apply_in (s := 3) _ (bs 0) (x0 ∘ π0) r c]
      simp only [Function.comp_apply, hx0, readRecs]
    · rw [hsi i hi, Equiv.Perm.coe_one, id, hm', PerfORAM.writeRecs_apply_out]
      · simp only [Shuf.zW]
        rw [if_neg (by rcases h.hBQ i with h1 | h1 <;> omega)]
      · have := h.hrz 0
        rcases h.hRD i 0 hi with h1 | h1 <;> omega
  have hgY : (fun j => decElem (g j)) = cat ns (fun i r => readArrAt (bs i) (ns i) mem (σs i r)) := by
    funext j
    simp only [hg, gath, cat, dec_nrm hw]
    rw [← hY']
    simp only [readArrAt, entAt]
    congr 1
  have hcat : cat ns (fun i r => readArrAt (bs i) (ns i) mem (σs i r)) =
      cat ns (fun i => readArrAt (bs i) (ns i) mem) ∘ OptShuffle.multiBlockPerm ns σs :=
    cat_comp ns (fun i => readArrAt (bs i) (ns i) mem) _
  have hZp : Z.Perm (flatS (srcB ns bs mem)) := by
    have p1 : Z.Perm (List.ofFn fun j => decElem (y j)) := by
      rw [hZ]; exact Equiv.Perm.ofFn_comp_perm (σc mk) (fun j => decElem (y j))
    have e2 : (fun j => decElem (y j)) = (fun j => decElem (g j)) ∘ e1.symm ∘ π1 := by
      funext j
      simp only [hy, nrmA, dec_nrm hw, hπ1, Function.comp_apply]
    have p2 : (List.ofFn fun j => decElem (y j)).Perm (List.ofFn fun j => decElem (g j)) := by
      rw [e2]
      refine (Equiv.Perm.ofFn_comp_perm (e1.symm * π1) _).trans ?_
      rfl
    have p3 : (List.ofFn fun j => decElem (g j)).Perm (List.ofFn (cat ns fun i => readArrAt (bs i) (ns i) mem)) := by
      rw [hgY, hcat]
      exact Equiv.Perm.ofFn_comp_perm _ _
    exact p1.trans (p2.trans (p3.trans (cat_perm ns _)))
  have hpre : PreC Z := by
    intro i j hi hj hij hs
    simp only [hZ, List.getElem_ofFn] at hs ⊢
    have hsy : ∀ q, mkR (y q) = (decElem (y q)).isSome := fun q => by
      simp only [hy, nrmA]; exact mkR_dec hw _
    have := hT y ⟨i, by simpa [hZ] using hi⟩ ⟨j, by simpa [hZ] using hj⟩ hij
    rw [← hsy]; rw [← hsy] at hs
    exact this hs
  obtain ⟨hDI, hfk⟩ := load_of_perm Z (srcB ns bs mem) nT hZp hpre hok
  exact ⟨dk_comp _ π2 hDI, fun k => by rw [findKey_comp _ π2 hDI, hfk]⟩
end load
theorem srcB_eq (a : Access.APar w) (p : Rebuild.RPar w) (nT : ℕ → ℕ) (d1 : ℕ) (n1 : ℕ → ℕ) (c : ℕ)
    (m : Mem w) (hT : ∀ i, 3 * nT i ≤ a.cSp i) :
    srcB (blk (n1 c) nT (xsF a p c)) (blk d1 a.cbase (xsF a p c)) m = bSrcs a p nT d1 n1 c m := by
  unfold srcB bSrcs
  rw [List.ofFn_succ]
  congr 1
  rw [← List.ofFn_getElem_eq_map]
  congr 1; funext j
  simp only [blk_succ]
  rw [readArr_view _ _ _ _ (hT _)]
  rfl
theorem rcon_cBs_load (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
    (a : Access.APar w) (p : Rebuild.RPar w) (nT : ℕ → ℕ) (d1 : ℕ) (n1 : ℕ → ℕ)
    (rz : (c : ℕ) → Fin ((xsF a p c).length + 1) → ℕ) (W Q : ℕ)
    (hB : ∀ c, p.cB c = cBs hO hM hC hR (blk (n1 c) nT (xsF a p c)) (blk d1 a.cbase (xsF a p c)) (rz c) W Q
      (a.cbase (p.tj c)) (a.cSp (p.tj c)) (nT (p.tj c)))
    (hT : ∀ i, 3 * nT i ≤ a.cSp i)
    (hL : ∀ c, BSL (w := w) (blk (n1 c) nT (xsF a p c)) (blk d1 a.cbase (xsF a p c)) (rz c) W Q
      (a.cbase (p.tj c)) (a.cSp (p.tj c)) (nT (p.tj c))) :
    ∀ c (t : Circuit.Tape (p.cB c)) (m : Mem w),
      SrcOk (bSrcs a p nT d1 n1 c m) (nT (p.tj c)) →
      ∃ I : Fin (nT (p.tj c)) → Elem w,
        view (a.cbase (p.tj c)) (a.cSp (p.tj c)) (Circuit.run (p.cB c) t m) = loadArr I ∧
        DistinctKeys I ∧ ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 → findKey I k = nwFind k (bSrcs a p nT d1 n1 c m) := by
  intro c t m hok
  rw [← srcB_eq a p nT d1 n1 c m hT] at hok ⊢
  have key : ∀ (cc : Circuit (OblivRAM.Word w)), cc = cBs hO hM hC hR (blk (n1 c) nT (xsF a p c))
      (blk d1 a.cbase (xsF a p c)) (rz c) W Q (a.cbase (p.tj c)) (a.cSp (p.tj c)) (nT (p.tj c)) →
      ∀ t : Circuit.Tape cc, ∃ I : Fin (nT (p.tj c)) → Elem w,
        view (a.cbase (p.tj c)) (a.cSp (p.tj c)) (Circuit.run cc t m) = loadArr I ∧
        DistinctKeys I ∧ ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 →
          findKey I k = nwFind k (srcB (blk (n1 c) nT (xsF a p c)) (blk d1 a.cbase (xsF a p c)) m) := by
    intro cc e t
    subst e
    obtain ⟨I, h1, h2, h3⟩ := cBs_load hO hM hC hR (hL c) m t hok
    exact ⟨I, h1, h2, fun k _ => h3 k⟩
  exact key _ (hB c) t
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.PCorr
open OblivRAM OblivRAMLib Headline.Dict Headline.PExec
variable {w K NP : ℕ}
variable {σ : Type} (NP)
def AddrRun (p : List (LIns σ w)) (s : σ) (mL : Mem w) : Prop :=
  ∀ q ∈ (lexec p s mL).2.2, q.2.1 < NP
end Headline.PCorr
end
section
set_option autoImplicit false
namespace Headline.Inst
open OblivRAM OblivRAMLib OblivRAMLib.Machine Headline.Regmap Headline.Dict Headline.PExec Headline.DOp Headline.Access Headline.Rebuild Headline.GRun Headline.HSched
variable {w : ℕ}
namespace IPar
variable (I : IPar w)
theorem lev_disj {i j : ℕ} (h : i ≠ j) (x : ℕ) (hi : I.cOff i ≤ x ∧ x < I.cOff i + 990 + I.cSp i) :
    x < I.cOff j ∨ I.cOff j + 990 + I.cSp j ≤ x := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · have := I.cOff_mono h'; omega
  · have := I.cOff_mono h'; omega
theorem rhyp (c : ℕ) (hw : 990 < 2 ^ w) (hKw : I.K < 2 ^ w) (hK : 0 < I.K) (hnX : I.nX < 2 ^ w)
    (hCX : I.CX c < 2 ^ w * 2 ^ w) (hcCE : ∀ j < I.K, I.cCE j < 2 ^ w * 2 ^ w)
    (hcCB : ∀ j < I.K, I.cCB j < 2 ^ w * 2 ^ w) (hnB : 3 * I.nE c + 1 < 2 ^ w)
    (hCB : I.CB c < 2 ^ w * 2 ^ w) (hA : COk (I.cA c)) (hB : COk (I.cB c)) (hC : COk (I.cC c)) :
    RHyp I.toA I.toR c :=
  ⟨hw, hKw, hnX, hCX, hcCE, hcCB _ (tgt_lt hK _), hnB, hCB, hA, hB, hC⟩
end IPar
end Headline.Inst
end
section
set_option autoImplicit false
namespace Headline.CircAS
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.CircC Headline.CircA Headline.CircA1
variable {w : ℕ}
theorem tg_ofNat_self (e : Ent w) : Word.ofNat w (tg e) = e 1 := by
  apply Fin.ext; simp only [tg]; exact val_ofNat (e 1).2
theorem eta3 (e : Ent w) : ![e 0, e 1, e 2] = e := by
  funext c; fin_cases c <;> rfl
section pass
variable (Q T : ℕ)
def go : Ent w → List (Ent w) → List (Ent w)
  | _, [] => []
  | x, y :: ys => fstep Q T x y :: go (fstep Q T x y) ys
def fpass : List (Ent w) → List (Ent w)
  | [] => []
  | x :: l => x :: go Q T x l
def FP (L : List (Ent w)) (y : Ent w) : Ent w :=
  match L.find? (fk (key y)) with
  | some h => if h = y then y else mk Q y (frT T h)
  | none => y
def GF (x : Ent w) (l : List (Ent w)) (y : Ent w) : Ent w :=
  if key y = key x then mk Q y (cx Q T x) else FP Q T l y
theorem FP_some {L : List (Ent w)} {y h : Ent w} (hf : L.find? (fk (key y)) = some h) :
    FP Q T L y = if h = y then y else mk Q y (frT T h) := by
  unfold FP; rw [hf]
variable {Q T}
theorem tg_mk (hQ : 4 * Q ≤ 2 ^ w) {e : Ent w} (b : Bool) (h : tg e < Q) :
    tg (mk Q e b) = tg e + Q + 2 * Q * b.toNat := by
  simp only [tg, mk]
  rw [show (e 1).val % Q = (e 1).val from Nat.mod_eq_of_lt h]
  exact val_ofNat (by cases b <;> simp [tg] at h ⊢ <;> omega)
theorem nb_mk (hQ : 4 * Q ≤ 2 ^ w) {e : Ent w} (b : Bool) (h : tg e < Q) : nb Q (mk Q e b) = true := by
  have hQ0 : 0 < Q := by unfold tg at h; omega
  unfold nb; rw [tg_mk hQ b h]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero, decide_eq_true_eq]
  · rw [show tg e + Q = tg e + Q * 1 by ring, Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt h]
  · rw [show tg e + Q + 2 * Q = tg e + Q * 3 by ring, Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt h]
theorem cb_mk (hQ : 4 * Q ≤ 2 ^ w) {e : Ent w} (b : Bool) (h : tg e < Q) : cb Q (mk Q e b) = b := by
  have hQ0 : 0 < Q := by unfold tg at h; omega
  unfold cb; rw [tg_mk hQ b h]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero, decide_eq_true_eq,
    decide_eq_false_iff_not]
  · rw [show tg e + Q = tg e + Q * 1 by ring, Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt h]; omega
  · rw [show tg e + Q + 2 * Q = tg e + Q * 3 by ring, Nat.add_mul_div_left _ _ hQ0, Nat.div_eq_of_lt h]
theorem cx_mk (hQ : 4 * Q ≤ 2 ^ w) {e : Ent w} (b : Bool) (h : tg e < Q) : cx Q T (mk Q e b) = b := by
  unfold cx; rw [nb_mk hQ b h, if_pos rfl, cb_mk hQ b h]
theorem nb_small {e : Ent w} (h : tg e < Q) : nb Q e = false := by
  unfold nb; rw [Nat.div_eq_of_lt h]; simp
theorem cx_small {e : Ent w} (h : tg e < Q) : cx Q T e = frT T e := by
  unfold cx; rw [nb_small h]; rfl
theorem mk_ne {e : Ent w} (hQ : 4 * Q ≤ 2 ^ w) (b : Bool) (h : tg e < Q) {z : Ent w} (hz : tg z < Q) :
    mk Q e b ≠ z := by
  intro hh; have := tg_mk hQ b h; rw [hh] at this; omega
theorem find_cons_self (y : Ent w) (l : List (Ent w)) : (y :: l).find? (fk (key y)) = some y := by
  simp [fk]
theorem find_cons_ne {y z : Ent w} (l : List (Ent w)) (h : key z ≠ key y) :
    (y :: l).find? (fk (key z)) = l.find? (fk (key z)) := by
  rw [List.find?_cons]
  have : fk (key z) y = false := by simp only [fk, decide_eq_false_iff_not]; exact fun e => h e.symm
  rw [this]
theorem go_spec (hQ : 4 * Q ≤ 2 ^ w) :
    ∀ (l : List (Ent w)) (x : Ent w), Dict.Sorted (x :: l) → l.Nodup → x ∉ l → (∀ y ∈ l, tg y < Q) →
      go Q T x l = l.map (GF Q T x l)
  | [], _, _, _, _, _ => rfl
  | y :: ys, x, hs, hnd, hxn, hlt => by
    unfold Dict.Sorted at hs
    rw [List.pairwise_cons] at hs
    have hsy := hs.2
    rw [List.pairwise_cons] at hsy
    have hyH : tg y < Q := hlt y List.mem_cons_self
    have hny : y ∉ ys := (List.nodup_cons.1 hnd).1
    set y' := fstep Q T x y with hy'
    have hkey' : key y' = key y := by simp only [hy', fstep]; split_ifs <;> rfl
    have hy'n : y' ∉ ys := by
      simp only [hy', fstep]; split_ifs
      · exact fun hm => mk_ne hQ _ hyH (hlt _ (List.mem_cons_of_mem _ hm)) rfl
      · exact hny
    have hs' : Dict.Sorted (y' :: ys) := by
      unfold Dict.Sorted; rw [List.pairwise_cons]
      exact ⟨fun z hz => by rw [hkey']; exact hsy.1 z hz, hsy.2⟩
    have ih := go_spec hQ ys y' hs' (List.nodup_cons.1 hnd).2 hy'n (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
    show y' :: go Q T y' ys = (y :: ys).map (GF Q T x (y :: ys))
    rw [ih, List.map_cons]
    have hxy : key x ≤ key y := hs.1 y List.mem_cons_self
    congr 1
    · simp only [hy', fstep, GF]
      by_cases hk : key y = key x
      · rw [if_pos hk.symm, if_pos hk]
      · rw [if_neg (fun h : key x = key y => hk h.symm), if_neg hk, FP_some Q T (find_cons_self y ys), if_pos rfl]
    · apply List.map_congr_left
      intro z hz
      have hyz : key y ≤ key z := hsy.1 z hz
      have hzy : y ≠ z := fun h => hny (h ▸ hz)
      unfold GF
      by_cases hk : key y = key x
      · have hc : cx Q T y' = cx Q T x := by
          simp only [hy', fstep, if_pos hk.symm]; exact cx_mk hQ _ hyH
        rw [hkey', hc]
        by_cases hzk : key z = key y
        · rw [if_pos hzk, if_pos (hzk.trans hk)]
        · rw [if_neg hzk, if_neg (fun h => hzk (h.trans hk.symm))]
          unfold FP; rw [find_cons_ne ys hzk]
      · have hy'e : y' = y := by simp only [hy', fstep, if_neg (fun h : key x = key y => hk h.symm)]
        rw [hy'e]
        by_cases hzk : key z = key y
        · rw [if_pos hzk, if_neg (fun h => hk (hzk.symm.trans h))]
          rw [FP_some Q T (show (y :: ys).find? (fk (key z)) = some y by rw [hzk]; exact find_cons_self y ys),
            if_neg hzy, cx_small hyH]
        · rw [if_neg hzk, if_neg (fun h => by omega)]
          unfold FP; rw [find_cons_ne ys hzk]
theorem fpass_spec (hQ : 4 * Q ≤ 2 ^ w) (L : List (Ent w)) (hs : Dict.Sorted L) (hnd : L.Nodup)
    (hlt : ∀ y ∈ L, tg y < Q) : fpass Q T L = L.map (FP Q T L) := by
  rcases L with _ | ⟨x, l⟩
  · rfl
  have hx := hlt x List.mem_cons_self
  show x :: go Q T x l = (x :: l).map (FP Q T (x :: l))
  have hs2 := hs
  unfold Dict.Sorted at hs2
  rw [go_spec hQ l x hs (List.nodup_cons.1 hnd).2 (List.nodup_cons.1 hnd).1
    (fun y hy => hlt y (List.mem_cons_of_mem _ hy)), List.map_cons]
  congr 1
  · rw [FP_some Q T (find_cons_self x l), if_pos rfl]
  · apply List.map_congr_left
    intro y hy
    have hxy : x ≠ y := fun h => (List.nodup_cons.1 hnd).1 (h ▸ hy)
    unfold GF
    by_cases hk : key y = key x
    · rw [if_pos hk, FP_some Q T (show (x :: l).find? (fk (key y)) = some x by rw [hk]; exact find_cons_self x l),
        if_neg hxy, cx_small hx]
    · rw [if_neg hk]; unfold FP; rw [find_cons_ne l hk]
end pass
section sem
variable (Q T : ℕ)
def ldL : ℕ → List (Ent w) → List (Ent w)
  | _, [] => []
  | j, e :: V => ldP T j e :: ldL (j + 1) V
def hdF (V : List (Ent w)) (k : ℕ) : Bool := ((V.find? (fk k)).map fun h => decide (tg h % 4 = 0)) == some true
def stIf (stamp : Ent w → Ent w) (V : List (Ent w)) (e : Ent w) : Ent w :=
  if hdF V (key e) = true then stamp e else e
variable {Q T}
theorem key_ldP_real {j : ℕ} {e : Ent w} (h : realE e = true) : key (ldP T j e) = key e := by
  unfold ldP; rw [if_pos h]; rfl
theorem realE_ldP (j : ℕ) (e : Ent w) : realE (ldP T j e) = realE e := by
  unfold ldP
  split_ifs with h
  · rfl
  · simp only [realE, key, Matrix.cons_val_zero, dumW_val]; simp at h ⊢; exact h
theorem tg_ldP (hT : 0 < T) {j : ℕ} (e : Ent w) (hj : (j + 1) * T ≤ 2 ^ w) :
    tg (ldP T j e) = j * T + (if realE e = true then tg e % T else 0) := by
  have := Nat.mod_lt (tg e) hT
  unfold ldP; split_ifs
  · show (Word.ofNat w _).val = _; rw [val_ofNat (by rw [Nat.succ_mul] at hj; omega)]
  · show (Word.ofNat w _).val = _; rw [val_ofNat (by rw [Nat.succ_mul] at hj; omega)]; simp
theorem mem_ldL : ∀ (j : ℕ) (V : List (Ent w)) (y : Ent w),
    y ∈ ldL T j V ↔ ∃ i, ∃ h : i < V.length, y = ldP T (j + i) V[i]
  | _, [], y => by simp [ldL]
  | j, e :: V, y => by
    simp only [ldL, List.mem_cons, mem_ldL (j + 1) V y, List.length_cons]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨i + 1, by omega, by simp [Nat.add_assoc, Nat.add_comm 1 i]⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · left; simp
      · right; exact ⟨i, by omega, by simp [Nat.add_assoc, Nat.add_comm 1 i]⟩
theorem ldL_incr (hT : 0 < T) : ∀ (j : ℕ) (V : List (Ent w)), (j + V.length) * T ≤ 2 ^ w →
    (ldL T j V).Pairwise (fun a b => tg a < tg b)
  | _, [], _ => List.Pairwise.nil
  | j, e :: V, hb => by
    simp only [List.length_cons] at hb
    rw [ldL, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ldL_incr hT (j + 1) V (by rw [Nat.add_assoc, Nat.add_comm 1]; exact hb)⟩
    obtain ⟨i, hi, rfl⟩ := (mem_ldL (j + 1) V y).1 hy
    rw [tg_ldP hT e (by nlinarith), tg_ldP hT _ (by nlinarith)]
    have h1 : (if realE e = true then tg e % T else 0) < T := by split_ifs <;> [exact Nat.mod_lt _ hT; exact hT]
    have h2 : j * T + T ≤ (j + 1 + i) * T := by nlinarith
    omega
theorem ldL_lt (hT : 0 < T) : ∀ (j : ℕ) (V : List (Ent w)), (j + V.length) * T ≤ 2 ^ w →
    ∀ y ∈ ldL T j V, tg y < (j + V.length) * T := by
  intro j V hb y hy
  obtain ⟨i, hi, rfl⟩ := (mem_ldL j V y).1 hy
  rw [tg_ldP hT _ (by nlinarith)]
  have h1 : (if realE V[i] = true then tg V[i] % T else 0) < T := by
    split_ifs <;> [exact Nat.mod_lt _ hT; exact hT]
  have : (j + i + 1) * T ≤ (j + V.length) * T := Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem find_least {L : List (Ent w)} (hinc : L.Pairwise (fun a b => tg a < tg b)) {k : ℕ} {h : Ent w}
    (hf : L.find? (fk k) = some h) : ∀ z ∈ L, key z = k → tg h ≤ tg z := by
  induction L with
  | nil => simp at hf
  | cons x xs ih =>
    rw [List.pairwise_cons] at hinc
    rw [List.find?_cons] at hf
    intro z hz hzk
    by_cases hx : fk k x = true
    · rw [hx] at hf; cases hf
      rcases List.mem_cons.1 hz with rfl | hz
      · exact le_rfl
      · exact le_of_lt (hinc.1 z hz)
    · rw [Bool.not_eq_true] at hx; rw [hx] at hf
      rcases List.mem_cons.1 hz with rfl | hz
      · simp [fk, hzk] at hx
      · exact ih hinc.2 hf z hz hzk
theorem inj_of_incr {M : List (Ent w)} (hinc : M.Pairwise (fun a b => tg a < tg b)) :
    ∀ a ∈ M, ∀ b ∈ M, tg a = tg b → a = b := by
  induction M with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hinc
    intro a ha b hb hab
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · subst h1; have := hinc.1 b h2; omega
    · subst h2; have := hinc.1 a h1; omega
    · exact ih hinc.2 a h1 b h2 hab
theorem find_eq_of_least {L M : List (Ent w)} (hp : L.Perm M) (hinj : M.Pairwise (fun a b => tg a < tg b))
    (hL : ∀ k h, L.find? (fk k) = some h → ∀ z ∈ L, key z = k → tg h ≤ tg z) (k : ℕ) :
    L.find? (fk k) = M.find? (fk k) := by
  cases hl : L.find? (fk k) with
  | none =>
    cases hm : M.find? (fk k) with
    | none => rfl
    | some h =>
      have := List.mem_of_find?_eq_some hm
      rw [List.find?_eq_none] at hl
      exact absurd (List.find?_some hm) (hl h (hp.symm.subset this))
  | some h =>
    have hh := List.mem_of_find?_eq_some hl
    have hk : key h = k := key_of_find hl
    obtain ⟨h', hm⟩ := find_isSome_of_mem (hp.subset hh) hk
    rw [hm]
    have hh' := List.mem_of_find?_eq_some hm
    have hk' : key h' = k := key_of_find hm
    have a1 := hL k h hl h' (hp.symm.subset hh') hk'
    have a2 := find_least hinj hm h (hp.subset hh) hk
    have heq : tg h = tg h' := le_antisymm a1 a2
    rw [inj_of_incr hinj h (hp.subset hh) h' hh' heq]
theorem frT_find_ldL (hT4 : 4 ∣ T) (hT : 0 < T) (k : ℕ) (hk : k < 2 ^ w - 1) :
    ∀ (j : ℕ) (V : List (Ent w)), (j + V.length) * T ≤ 2 ^ w →
      ((ldL T j V).find? (fk k)).map (frT T) = (V.find? (fk k)).map fun h => decide (tg h % 4 = 0)
  | _, [], _ => rfl
  | j, e :: V, hb => by
    simp only [List.length_cons] at hb
    have ih := frT_find_ldL hT4 hT k hk (j + 1) V (by rw [Nat.add_assoc, Nat.add_comm 1]; exact hb)
    rw [ldL, List.find?_cons, List.find?_cons]
    by_cases hr : realE e = true
    · have hke : fk k (ldP T j e) = fk k e := by simp only [fk, key_ldP_real hr]
      rw [hke]
      cases hfe : fk k e
      · exact ih
      · simp only [Option.map_some, frT]
        rw [tg_ldP hT e (by nlinarith), if_pos hr]
        congr 1
        apply Bool.eq_iff_iff.2
        simp only [decide_eq_true_eq]
        rw [show j * T + tg e % T = T * j + tg e % T by ring, Nat.mul_add_mod, Nat.mod_mod,
          Nat.mod_mod_of_dvd _ hT4]
    · have h1 : fk k (ldP T j e) = false := by
        unfold ldP; rw [if_neg hr]; simp only [fk, key, Matrix.cons_val_zero, dumW_val, decide_eq_false_iff_not]
        omega
      have h2 : fk k e = false := by
        simp only [fk, decide_eq_false_iff_not]; intro he
        simp only [realE, decide_eq_true_eq] at hr; omega
      rw [h1, h2]; exact ih
def clampT (e : Ent w) : Ent w := ![e 0, Word.ofNat w (tg e % T), e 2]
theorem clampT_self {e : Ent w} (h : tg e < T) : clampT (T := T) e = e := by
  unfold clampT; rw [Nat.mod_eq_of_lt h, tg_ofNat_self]; exact eta3 e
theorem realE_mk (e : Ent w) (b : Bool) : realE (mk Q e b) = realE e := rfl
theorem orig_mk (hQ : 4 * Q ≤ 2 ^ w) {y : Ent w} (b : Bool) (h : tg y < Q) :
    orig Q T (mk Q y b) = orig Q T y := by
  unfold orig
  rw [tg_mk hQ b h, show tg y + Q + 2 * Q * b.toNat = tg y + Q * (1 + 2 * b.toNat) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  rfl
theorem orig_ldP (hT : 0 < T) {j : ℕ} {e : Ent w} (hr : realE e = true) (hj : (j + 1) * T ≤ Q) (hQ : Q ≤ 2 ^ w) :
    orig Q T (ldP T j e) = clampT (T := T) e := by
  have ht := tg_ldP hT e (le_trans hj hQ)
  rw [if_pos hr] at ht
  have h1 : tg (ldP T j e) < Q := by
    have := Nat.mod_lt (tg e) hT; rw [ht]; nlinarith
  unfold orig clampT
  rw [Nat.mod_eq_of_lt h1, ht, show j * T + tg e % T = T * j + tg e % T by ring, Nat.mul_add_mod, Nat.mod_mod]
  unfold ldP; rw [if_pos hr]; rfl
theorem pos_ldP (hT : 0 < T) {j : ℕ} {e : Ent w} (hr : realE e = true) (hj : (j + 1) * T ≤ Q) (hQ : Q ≤ 2 ^ w) :
    tg (ldP T j e) % Q / T = j := by
  have ht := tg_ldP hT e (le_trans hj hQ)
  rw [if_pos hr] at ht
  have h0 := Nat.mod_lt (tg e) hT
  have h1 : tg (ldP T j e) < Q := by rw [ht]; nlinarith
  rw [Nat.mod_eq_of_lt h1, ht, show j * T + tg e % T = tg e % T + T * j by ring, Nat.add_mul_div_left _ _ hT,
    Nat.div_eq_of_lt h0, Nat.zero_add]
theorem fm_FP_real (hQ : 4 * Q ≤ 2 ^ w) (hT : 0 < T) (nL : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w)
    (W0 : List (Ent w)) (j : ℕ) (e : Ent w) (hr : realE e = true) (hj : (j + 1) * T ≤ Q) (h : Ent w)
    (hf : W0.find? (fk (key e)) = some h) :
    fmP Q T nL kp stamp (FP Q T W0 (ldP T j e)) =
      if nL ≤ j ∧ kp (clampT (T := T) e) = true then
        (if h ≠ ldP T j e ∧ frT T h = true then stamp (clampT (T := T) e) else clampT (T := T) e)
      else dumE := by
  have hQw : Q ≤ 2 ^ w := by omega
  have hy : tg (ldP T j e) < Q := by
    have ht := tg_ldP hT e (le_trans hj hQw); rw [if_pos hr] at ht
    have := Nat.mod_lt (tg e) hT; rw [ht]; nlinarith
  have hfy : W0.find? (fk (key (ldP T j e))) = some h := by rw [key_ldP_real hr]; exact hf
  have hry : realE (ldP T j e) = true := by rw [realE_ldP]; exact hr
  rw [FP_some Q T hfy]
  by_cases hh : h = ldP T j e
  · rw [if_pos hh]
    unfold fmP
    rw [nb_small hy, orig_ldP hT hr hj hQw, pos_ldP hT hr hj hQw]
    simp only [hry, true_and, Bool.false_eq_true, false_and, if_false]
    by_cases hc : nL ≤ j ∧ kp (clampT (T := T) e) = true
    · rw [if_pos hc, if_pos hc, if_neg (fun h' => h'.1 hh)]
    · rw [if_neg hc, if_neg hc]
  · rw [if_neg hh]
    unfold fmP
    rw [realE_mk, orig_mk hQ _ hy, nb_mk hQ _ hy, cb_mk hQ _ hy, orig_ldP hT hr hj hQw]
    have hp : tg (mk Q (ldP T j e) (frT T h)) % Q / T = j := by
      rw [tg_mk hQ _ hy, show tg (ldP T j e) + Q + 2 * Q * (frT T h).toNat =
        tg (ldP T j e) + Q * (1 + 2 * (frT T h).toNat) by ring, Nat.add_mul_mod_self_left]
      exact pos_ldP hT hr hj hQw
    rw [hp]
    simp only [hry, true_and]
    by_cases hc : nL ≤ j ∧ kp (clampT (T := T) e) = true
    · rw [if_pos hc, if_pos hc]
      by_cases hb : frT T h = true
      · rw [if_pos hb, if_pos ⟨hh, hb⟩]
      · rw [if_neg hb, if_neg (fun h' => hb h'.2)]
    · rw [if_neg hc, if_neg hc]
theorem fm_FP_nonreal (nL : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w)
    (W0 : List (Ent w)) (j : ℕ) (e : Ent w) (hr : realE e = false) :
    realE (fmP Q T nL kp stamp (FP Q T W0 (ldP T j e))) = false := by
  have hry : realE (ldP T j e) = false := by rw [realE_ldP]; exact hr
  have hFP : realE (FP Q T W0 (ldP T j e)) = false := by
    unfold FP; split
    · split_ifs
      · exact hry
      · rw [realE_mk]; exact hry
    · exact hry
  unfold fmP; rw [if_neg (by rw [hFP]; simp)]; exact realE_dumE
theorem ldL_append : ∀ (j : ℕ) (U U' : List (Ent w)), ldL T j (U ++ U') = ldL T j U ++ ldL T (j + U.length) U'
  | _, [], _ => by simp [ldL]
  | j, e :: U, U' => by
    simp only [List.cons_append, ldL, ldL_append (j + 1) U U', List.length_cons]
    rw [show j + 1 + U.length = j + (U.length + 1) by omega]
theorem filter_map_ldL (F : Ent w → Ent w) (g : Ent w → Bool) (hf : Ent w → Ent w) :
    ∀ (j : ℕ) (U : List (Ent w)),
      (∀ i (hi : i < U.length), realE (F (ldP T (j + i) U[i])) = g U[i] ∧
        (g U[i] = true → F (ldP T (j + i) U[i]) = hf U[i])) →
      ((ldL T j U).map F).filter realE = (U.filter g).map hf
  | _, [], _ => rfl
  | j, e :: U, hp => by
    have ih := filter_map_ldL F g hf (j + 1) U fun i hi => by
      have := hp (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    have h0 := hp 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [ldL, List.map_cons, List.filter_cons, List.filter_cons, ih, h0.1]
    split_ifs with hg
    · rw [h0.2 hg, List.map_cons]
    · rfl
theorem passes_perm (hQ : 4 * Q ≤ 2 ^ w) (hT : 0 < T) (hT4 : 4 ∣ T) (kp : Ent w → Bool)
    (stamp : Ent w → Ent w) (hst : ∀ e, key (stamp e) = key e) (hkp : ∀ e, kp e = true → tg e % 4 ≠ 0)
    (VL VB : List (Ent w)) (n2 : ℕ) (hN : (VL.length + VB.length + n2) * T ≤ Q)
    (hVB : ∀ e ∈ VB, realE e = true → tg e < T)
    (Z : List (Ent w)) (hZs : Dict.Sorted Z) (hZp : Z.Perm (ldL T 0 (VL ++ VB ++ List.replicate n2 dumE))) :
    (((fpass Q T (bpass Z)).map (fmP Q T VL.length kp stamp)).filter realE).Perm
      ((VB.filter fun e => realE e && kp e).map (stIf stamp (VL ++ VB))) := by
  have hQw : Q ≤ 2 ^ w := by omega
  set V' := VL ++ VB ++ List.replicate n2 dumE with hV'
  set W0 := ldL T 0 V' with hW0
  have hlen : V'.length = VL.length + VB.length + n2 := by simp [hV']; omega
  have hb : (0 + V'.length) * T ≤ 2 ^ w := by rw [hlen, Nat.zero_add]; exact le_trans hN hQw
  have hinc := ldL_incr hT 0 V' hb
  have hltW : ∀ y ∈ W0, tg y < Q := fun y hy =>
    lt_of_lt_of_le (ldL_lt hT 0 V' hb y hy) (by rw [hlen, Nat.zero_add]; exact hN)
  have hp := bpass_perm Z
  set L := bpass Z
  have hpW : L.Perm W0 := hp.trans hZp
  have hndW : W0.Nodup := hinc.imp fun {a b} h hab => by rw [hab] at h; exact lt_irrefl _ h
  have hndL : L.Nodup := hpW.nodup_iff.2 hndW
  have hsL : Dict.Sorted L := bpass_sorted Z hZs
  have hltL : ∀ y ∈ L, tg y < Q := fun y hy => hltW y (hpW.subset hy)
  rw [fpass_spec hQ L hsL hndL hltL, List.map_map]
  have hfind : ∀ k, L.find? (fk k) = W0.find? (fk k) :=
    find_eq_of_least hpW hinc fun k h hf z hz hzk => bpass_first Z hZs k h hf z (hp.subset hz) hzk
  have hFP : FP Q T L = FP Q T W0 := by funext y; unfold FP; rw [hfind]
  rw [hFP]
  refine ((hpW.map _).filter realE).trans (List.Perm.of_eq ?_)
  set F := fmP Q T VL.length kp stamp ∘ FP Q T W0
  rw [hW0, hV', ldL_append, ldL_append, List.map_append, List.map_append, List.filter_append,
    List.filter_append]
  have hz1 : ((ldL T 0 VL).map F).filter realE = [] := by
    have := filter_map_ldL F (fun _ => false) id 0 VL fun i hi => by
      refine ⟨?_, fun h => absurd h (by simp)⟩
      by_cases hr : realE VL[i] = true
      · have hm : ldP T (0 + i) VL[i] ∈ W0 := by
          rw [hW0, hV', ldL_append, ldL_append]
          exact List.mem_append_left _ (List.mem_append_left _ ((mem_ldL 0 VL _).2 ⟨i, hi, rfl⟩))
        obtain ⟨h, hf⟩ := find_isSome_of_mem (l := W0) (k := key VL[i]) hm (key_ldP_real hr)
        have hjb : (0 + i + 1) * T ≤ Q := by
          have : 0 + i + 1 ≤ VL.length + VB.length + n2 := by omega
          exact le_trans (Nat.mul_le_mul_right _ this) hN
        show realE (fmP Q T VL.length kp stamp (FP Q T W0 (ldP T (0 + i) VL[i]))) = false
        rw [fm_FP_real hQ hT _ kp stamp W0 _ _ hr hjb h hf, if_neg (by omega)]
        exact realE_dumE
      · exact fm_FP_nonreal _ kp stamp W0 _ _ (by simpa using hr)
    simpa using this
  have hz3 : ((ldL T (0 + (VL ++ VB).length) (List.replicate n2 dumE)).map F).filter realE = [] := by
    have := filter_map_ldL F (fun _ => false) id (0 + (VL ++ VB).length) (List.replicate n2 dumE) fun i hi => by
      refine ⟨?_, fun h => absurd h (by simp)⟩
      rw [List.getElem_replicate]
      exact fm_FP_nonreal _ kp stamp W0 _ _ realE_dumE
    simpa using this
  rw [hz1, hz3, List.nil_append, List.append_nil, Nat.zero_add]
  refine filter_map_ldL F (fun e => realE e && kp e) (stIf stamp (VL ++ VB)) VL.length VB fun i hi => ?_
  set e := VB[i]
  have hmem : e ∈ VB := List.getElem_mem hi
  have hposW : ldP T (VL.length + i) e ∈ W0 := by
    rw [hW0, hV', ldL_append, ldL_append]
    refine List.mem_append_left _ (List.mem_append_right _ ((mem_ldL _ VB _).2 ⟨i, hi, ?_⟩))
    rw [Nat.zero_add]
  by_cases hr : realE e = true
  · have hte := hVB e hmem hr
    have hcl : clampT (T := T) e = e := clampT_self hte
    obtain ⟨h, hf⟩ := find_isSome_of_mem (l := W0) (k := key e) hposW (key_ldP_real hr)
    have hjb : (VL.length + i + 1) * T ≤ Q := by
      have : VL.length + i + 1 ≤ VL.length + VB.length + n2 := by omega
      exact le_trans (Nat.mul_le_mul_right _ this) hN
    have hF : F (ldP T (VL.length + i) e) =
        if VL.length ≤ VL.length + i ∧ kp e = true then
          (if h ≠ ldP T (VL.length + i) e ∧ frT T h = true then stamp e else e) else dumE := by
      show fmP Q T VL.length kp stamp (FP Q T W0 (ldP T (VL.length + i) e)) = _
      rw [fm_FP_real hQ hT _ kp stamp W0 _ _ hr hjb h hf, hcl]
    have hfr : frT T h = hdF (VL ++ VB) (key e) := by
      have h1 := frT_find_ldL hT4 hT (key e) (by simpa [realE] using hr) 0 V' hb
      rw [← hW0, hf] at h1
      have h2 : V'.find? (fk (key e)) = (VL ++ VB).find? (fk (key e)) := by
        rw [hV', List.find?_append]
        obtain ⟨u, hu⟩ := find_isSome_of_mem (l := VL ++ VB) (List.mem_append_right _ hmem) rfl
        rw [hu]; rfl
      rw [h2] at h1
      unfold hdF
      rw [← h1]; simp
    have hkf : kp e = true → frT T (ldP T (VL.length + i) e) = false := by
      intro hk
      have := hkp e hk
      unfold frT
      rw [tg_ldP hT e (le_trans hjb hQw), if_pos hr, show (VL.length + i) * T + tg e % T =
        T * (VL.length + i) + tg e % T by ring, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_mod_of_dvd _ hT4]
      simpa using this
    refine ⟨?_, fun hg => ?_⟩
    · rw [hF]
      by_cases hk : kp e = true
      · rw [if_pos ⟨by omega, hk⟩]
        simp only [hr, hk, Bool.and_self]
        split_ifs
        · simp only [realE, hst]; exact hr
        · exact hr
      · rw [if_neg (fun h' => hk h'.2)]; simp [hk, realE_dumE]
    · have hk : kp e = true := by simpa [hr] using hg
      rw [hF, if_pos ⟨by omega, hk⟩, stIf, ← hfr]
      by_cases hb' : frT T h = true
      · rw [if_pos hb']
        rw [if_pos ⟨fun hh => by rw [hh, hkf hk] at hb'; exact absurd hb' (by simp), hb'⟩]
      · rw [if_neg (fun h' => hb' h'.2), if_neg hb']
  · refine ⟨?_, fun hg => absurd hg (by simp [hr])⟩
    show realE (fmP Q T VL.length kp stamp (FP Q T W0 (ldP T (VL.length + i) e))) = _
    rw [fm_FP_nonreal _ kp stamp W0 _ e (by simpa using hr)]
    simp [hr]
end sem
open OblivCircuit OptCompactLib
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem runD_fxC (Q T d : ℕ) (mem : Mem w) : runD (fxC Q T d) mem = fxG Q T d mem := by
  unfold fxC
  rw [runD_opC]; funext x
  split_ifs with h
  · unfold fxG; rw [entAt_restr d mem 0 (by norm_num), entAt_restr d mem 1 (by norm_num)]
    split_ifs
    · rfl
    · simp only [restrictL]; rw [if_pos h]
  · unfold fxG; rw [if_neg]; rw [mem_six] at h; omega
theorem fxG_out (Q T d : ℕ) (mem : Mem w) (x : ℕ) (hx : x < d + 3 ∨ d + 6 ≤ x) : fxG Q T d mem x = mem x := by
  unfold fxG; rw [if_neg (by omega)]
theorem entAt_fxG1 (Q T d : ℕ) (mem : Mem w) :
    entAt (fxG Q T d mem) (d + 3) 0 = fstep Q T (entAt mem d 0) (entAt mem d 1) := by
  funext c
  simp only [entAt, fxG]
  have hc := c.2
  rw [if_pos (by omega)]
  congr 1; apply Fin.ext; simp
theorem fpC_spec (Q T : ℕ) : ∀ (n d : ℕ) (mem : Mem w),
    (∀ x, x < d ∨ d + 3 * n ≤ x → runD (fpC Q T d n) mem x = mem x) ∧
      arr (runD (fpC Q T d n) mem) d n = fpass Q T (arr mem d n)
  | 0, d, mem => ⟨fun _ _ => rfl, rfl⟩
  | 1, d, mem => ⟨fun _ _ => rfl, by simp [fpC, runD, arr, fpass, go]⟩
  | n + 2, d, mem => by
    set m1 := fxG Q T d mem
    obtain ⟨hf, ha⟩ := fpC_spec Q T (n + 1) (d + 3) m1
    have hrun : runD (fpC Q T d (n + 2)) mem = runD (fpC Q T (d + 3) (n + 1)) m1 := by
      simp only [fpC]; rw [runD_append, runD_fxC]
    rw [hrun]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hf x (by omega)]; exact fxG_out Q T d mem x (by omega)
    · have hx0 : entAt (runD (fpC Q T (d + 3) (n + 1)) m1) d 0 = entAt mem d 0 := by
        funext c; simp only [entAt]; have := c.2
        rw [hf _ (by omega)]; exact fxG_out Q T d mem _ (by omega)
      have hrest : arr m1 (d + 3 + 3) n = arr mem (d + 3 + 3) n := by
        simp only [arr]; apply List.map_congr_left; intro j _; funext c
        simp only [entAt]; exact fxG_out Q T d mem _ (by omega)
      have hy : entAt mem d 1 = entAt mem (d + 3) 0 := by funext c; simp only [entAt]
      rw [arr_succ, hx0, ha, arr_succ m1, entAt_fxG1, hrest, arr_succ mem, arr_succ mem (d + 3), ← hy]
      rfl
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).Deterministic
  | 0, _ => det_nil
  | 1, _ => det_nil
  | n + 2, d => det_append (det_opC _ _ _) (det_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).MaxArity 6
  | 0, _ => arity_nil 6
  | 1, _ => arity_nil 6
  | n + 2, d => arity_append (arity_opC _ _ _ (by simp [six])) (arity_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_fpC (Q T : ℕ) : ∀ (n d : ℕ), (fpC (w := w) Q T d n).cost ≤ 6 * n
  | 0, _ => le_of_eq rfl
  | 1, _ => by simp [fpC, cost_nil]
  | n + 2, d => by
    simp only [fpC]; rw [cost_append, fxC, cost_opC]
    have := cost_fpC Q T (n + 1) (d + 3); simp [six]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_fpC (Q T : ℕ) : ∀ (n d : ℕ), CkPos.PosAr (fpC (w := w) Q T d n)
  | 0, _ => CkPos.pos_nil
  | 1, _ => CkPos.pos_nil
  | n + 2, d => CkPos.pos_append (CkPos.pos_opC _ _ _ (by simp [six])) (pos_fpC Q T (n + 1) (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_fpC (Q T : ℕ) : ∀ (n d : ℕ), ∀ g ∈ fpC (w := w) Q T d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [fpC] at hg
  | 1, _ => fun g hg => by simp [fpC] at hg
  | n + 2, d => fun g hg i => by
    simp only [fpC, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [fxC, opC, List.mem_singleton] at hg; subst hg
      have := mem_six.1 (List.get_mem (six d) i)
      simp only [gateOf]; omega
    · have := addr_fpC Q T (n + 1) (d + 3) g hg i; omega
theorem mem_three {d x : ℕ} : x ∈ three d ↔ d ≤ x ∧ x < d + 3 := by
  simp only [three, List.mem_cons, List.mem_nil_iff, or_false]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem entAt_restr3 (d : ℕ) (mem : Mem w) : entAt (restrictL (three d) mem) d 0 = entAt mem d 0 := by
  funext c
  simp only [entAt, restrictL]
  rw [if_pos (mem_three.2 (by have := c.2; omega))]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem runD_mrC (f : Ent w → Ent w) (d : ℕ) (mem : Mem w) : runD (mrC f d) mem = mrG f d mem := by
  unfold mrC
  rw [runD_opC]; funext x
  split_ifs with h
  · unfold mrG; rw [entAt_restr3 d mem]
    rw [mem_three] at h; rw [if_pos h, if_pos h]
  · unfold mrG; rw [if_neg]; rw [mem_three] at h; exact h
theorem entAt_mrG (f : Ent w → Ent w) (d : ℕ) (mem : Mem w) : entAt (mrG f d mem) d 0 = f (entAt mem d 0) := by
  funext c
  simp only [entAt, mrG]
  have hc := c.2
  rw [if_pos (by omega)]
  congr 1; apply Fin.ext; simp
theorem mpC_spec (f : Ent w → Ent w) : ∀ (n d : ℕ) (mem : Mem w),
    (∀ x, x < d ∨ d + 3 * n ≤ x → runD (mpC f d n) mem x = mem x) ∧
      arr (runD (mpC f d n) mem) d n = (arr mem d n).map f
  | 0, d, mem => ⟨fun _ _ => rfl, rfl⟩
  | n + 1, d, mem => by
    set m1 := mrG f d mem
    obtain ⟨hf, ha⟩ := mpC_spec f n (d + 3) m1
    have hrun : runD (mpC f d (n + 1)) mem = runD (mpC f (d + 3) n) m1 := by
      simp only [mpC]; rw [runD_append, runD_mrC]
    have hout : ∀ x, x < d ∨ d + 3 ≤ x → m1 x = mem x := by
      intro x hx; simp only [m1, mrG]; rw [if_neg (by omega)]
    rw [hrun]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [hf x (by omega), hout x (by omega)]
    · have hx0 : entAt (runD (mpC f (d + 3) n) m1) d 0 = f (entAt mem d 0) := by
        rw [← entAt_mrG f d mem]
        funext c; simp only [entAt]; rw [hf _ (by omega)]
      have hrest : arr m1 (d + 3) n = arr mem (d + 3) n := by
        simp only [arr]; apply List.map_congr_left; intro j _; funext c
        simp only [entAt]; exact hout _ (by omega)
      rw [arr_succ, hx0, ha, hrest, arr_succ mem, List.map_cons]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).Deterministic
  | 0, _ => det_nil
  | n + 1, d => det_append (det_opC _ _ _) (det_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).MaxArity 3
  | 0, _ => arity_nil 3
  | n + 1, d => arity_append (arity_opC _ _ _ (by simp [three])) (arity_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), (mpC f d n).cost ≤ 3 * n
  | 0, _ => le_of_eq rfl
  | n + 1, d => by
    simp only [mpC]; rw [cost_append, mrC, cost_opC]
    have := cost_mpC f n (d + 3); simp [three]; omega
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), CkPos.PosAr (mpC f d n)
  | 0, _ => CkPos.pos_nil
  | n + 1, d => CkPos.pos_append (CkPos.pos_opC _ _ _ (by simp [three])) (pos_mpC f n (d + 3))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem addr_mpC (f : Ent w → Ent w) : ∀ (n d : ℕ), ∀ g ∈ mpC f d n, ∀ i, d ≤ g.addr i ∧ g.addr i < d + 3 * n
  | 0, _ => fun g hg => by simp [mpC] at hg
  | n + 1, d => fun g hg i => by
    simp only [mpC, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [mrC, opC, List.mem_singleton] at hg; subst hg
      have := mem_three.1 (List.get_mem (three d) i)
      simp only [gateOf]; omega
    · have := addr_mpC f n (d + 3) g hg i; omega
theorem glG_t (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) : (glG (w := w) A d T a).t = d + a := by
  unfold glG; split_ifs <;> rfl
theorem glG_len (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) : (glG (w := w) A d T a).src.length ≤ 3 := by
  unfold glG; split_ifs <;> simp
theorem glG_src (A : List ℕ) (d : ℕ) (T : ℕ) (a : ℕ) :
    ∀ x ∈ (glG (w := w) A d T a).src, ∃ b ∈ A, b ≤ x ∧ x < b + 3 := by
  intro x hx
  unfold glG at hx
  split_ifs at hx with h1
  · have hb : A.getD (a / 3) 0 ∈ A := by
      rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    exact ⟨_, hb, by omega, by omega⟩
  · simp at hx
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem glC_spec (A : List ℕ) (d n2 : ℕ) (T : ℕ) (mem : Mem w)
    (hA : ∀ b ∈ A, b + 3 ≤ d ∨ d + 3 * (A.length + n2) ≤ b) :
    (∀ x, x < d ∨ d + 3 * (A.length + n2) ≤ x → runD (glC A d n2 T) mem x = mem x) ∧
      arr (runD (glC A d n2 T) mem) d (A.length + n2) =
        (List.range (A.length + n2)).map fun j => ldP T j ((A.map fun b => entAt mem b 0).getD j dumE) := by
  set gs := (List.range (3 * (A.length + n2))).map (glG (w := w) A d T)
  have hts : gs.map CExt.CG.t = (List.range (3 * (A.length + n2))).map (d + ·) := by
    simp only [gs, List.map_map]; apply List.map_congr_left; intro a _; exact glG_t _ _ _ _
  have hT : (gs.map CExt.CG.t).Nodup := by
    rw [hts]; exact List.nodup_range.map (fun a b h => by simpa using h)
  have hS : ∀ g ∈ gs, ∀ h ∈ gs, g.t ∉ h.src := by
    intro g hg h hh hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hh
    rw [List.mem_range] at ha hb
    rw [glG_t] at hm
    obtain ⟨c, hc, h1, h2⟩ := glG_src A d T b _ hm
    have := hA c hc
    omega
  obtain ⟨hf, hv⟩ := CExt.passC_spec gs hT hS mem
  have hval : ∀ a < 3 * (A.length + n2), runD (CExt.passC gs) mem (d + a) =
      ldP T (a / 3) (if a / 3 < A.length then entAt mem (A.getD (a / 3) 0) 0 else dumE)
        ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩ := by
    intro a ha
    have := hv (glG A d T a) (List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩)
    rw [glG_t] at this; rw [this]
    unfold glG
    split_ifs with h1
    · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      congr 2
      funext c; fin_cases c <;> simp [entAt]
    · rfl
  refine ⟨fun x hx => hf x ?_, ?_⟩
  · rw [hts]; intro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_range] at ha; omega
  · show arr (runD (CExt.passC gs) mem) d (A.length + n2) = _
    rw [arr]
    apply List.map_congr_left; intro j hj
    rw [List.mem_range] at hj
    funext c
    simp only [entAt]
    have hc := c.2
    rw [show d + 3 * j + ↑c = d + (3 * j + ↑c) by ring, hval (3 * j + c) (by omega)]
    have e1 : (3 * j + ↑c) / 3 = j := by omega
    have e2 : (⟨(3 * j + ↑c) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := Fin.ext (by simp)
    simp only [e1, e2]
    have : (if j < A.length then entAt mem (A.getD j 0) 0 else dumE) =
        (A.map fun b => entAt mem b 0).getD j dumE := by
      split_ifs with h
      · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
          List.getElem_map]
      · rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [this]
theorem sortS_arr (n d : ℕ) (m : Mem w) :
    (∀ x, x < d ∨ d + 3 * n ≤ x → runD (PerfORAM.sortS 3 n d (fun x => x.val)) m x = m x) ∧
    ∃ Z : List (Ent w), Dict.Sorted Z ∧ Z.Perm (arr m d n) ∧
      arr (runD (PerfORAM.sortS 3 n d (fun x => x.val)) m) d n = Z := by
  obtain ⟨t'⟩ := tapeNE (PerfORAM.sortS (w := w) 3 n d (fun x => x.val))
  obtain ⟨hs1, hs2⟩ := PerfORAM.sortS_spec 3 n d (by norm_num) (fun x => x.val) m t'
  rw [run_eq_runD _ (PerfORAM.det_sortS _ _ _ _)] at hs1
  rw [hs1]
  set σ := permOf (network n).comparators
    (fun i => (OptCompact.header (by norm_num) (OblivCircuit.readRecs w 3 n d m i)).val)
  refine ⟨fun x hx => ?_, List.ofFn (OblivCircuit.readRecs w 3 n d m ∘ σ), ?_, ?_, ?_⟩
  · simp only [PerfORAM.writeRecs]
    rw [dif_neg (by omega)]
  · unfold Dict.Sorted
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hs2 (le_of_lt hij)
  · refine (Equiv.Perm.ofFn_comp_perm σ _).trans ?_
    rw [ofFn_readRecs]
  · rw [arr_writeRecs]
theorem ldL_eq_range (T : ℕ) : ∀ (j : ℕ) (U : List (Ent w)),
    ldL T j U = (List.range U.length).map fun i => ldP T (j + i) (U.getD i dumE)
  | _, [] => rfl
  | j, e :: U => by
    rw [ldL, ldL_eq_range T (j + 1) U, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left; intro i _
    simp only [Function.comp_apply, List.getD_cons_succ]
    rw [show j + (i + 1) = j + 1 + i by omega]
theorem load_eq (T : ℕ) (U : List (Ent w)) (n2 : ℕ) :
    ((List.range (U.length + n2)).map fun j => ldP T j (U.getD j dumE)) =
      ldL T 0 (U ++ List.replicate n2 dumE) := by
  rw [ldL_eq_range]
  simp only [List.length_append, List.length_replicate, Nat.zero_add]
  apply List.map_congr_left; intro i hi
  rw [List.mem_range] at hi
  congr 1
  by_cases h : i < U.length
  · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left h]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_right (by omega), List.getElem_replicate]
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem det_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).Deterministic :=
  det_append (CExt.det_passC _) (det_append (PerfORAM.det_sortS _ _ _ _) (det_append (det_bpC _ _)
    (det_append (det_fpC _ _ _ _) (det_append (det_mpC _ _ _) (PerfORAM.det_sortS _ _ _ _)))))
section run
variable (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) (mem : Mem w)
  (hA : ∀ b ∈ A, b + 3 ≤ d2 ∨ d2 + 3 * (A.length + n2) ≤ b)
  (tp : Circuit.Tape (cA2s A nL d2 n2 Q T kp stamp))
include hA in
theorem cA2s_run :
    (∀ x, x < d2 ∨ d2 + 3 * (A.length + n2) ≤ x →
      Circuit.run (cA2s A nL d2 n2 Q T kp stamp) tp mem x = mem x) ∧
    ∃ Z Y : List (Ent w), Dict.Sorted Z ∧
      Z.Perm (ldL T 0 ((A.map fun b => entAt mem b 0) ++ List.replicate n2 dumE)) ∧ Dict.Sorted Y ∧
      Y.Perm ((fpass Q T (bpass Z)).map (fmP Q T nL kp stamp)) ∧
      arr (Circuit.run (cA2s A nL d2 n2 Q T kp stamp) tp mem) d2 (A.length + n2) = Y := by
  rw [run_eq_runD _ (det_cA2s A nL d2 n2 Q T kp stamp), cA2s, runD_append, runD_append, runD_append,
    runD_append, runD_append]
  set N := A.length + n2
  obtain ⟨hf1, ha1⟩ := glC_spec A d2 n2 T mem hA
  set m1 := runD (glC A d2 n2 T) mem
  obtain ⟨hf2, Z, hZs, hZp, ha2⟩ := sortS_arr N d2 m1
  set m2 := runD (PerfORAM.sortS 3 N d2 (fun x => x.val)) m1
  obtain ⟨hf3, ha3⟩ := bpC_spec N d2 m2
  set m3 := runD (bpC d2 N) m2
  obtain ⟨hf4, ha4⟩ := fpC_spec Q T N d2 m3
  set m4 := runD (fpC Q T d2 N) m3
  obtain ⟨hf5, ha5⟩ := mpC_spec (fmP Q T nL kp stamp) N d2 m4
  set m5 := runD (mpC (fmP Q T nL kp stamp) d2 N) m4
  obtain ⟨hf6, Y, hYs, hYp, ha6⟩ := sortS_arr N d2 m5
  have hl : (A.map fun b => entAt mem b 0).length = A.length := List.length_map _
  refine ⟨fun x hx => ?_, Z, Y, hZs, hZp.trans (List.Perm.of_eq ?_), hYs, hYp.trans (List.Perm.of_eq ?_), ha6⟩
  · rw [hf6 x hx, hf5 x hx, hf4 x hx, hf3 x hx, hf2 x hx, hf1 x hx]
  · rw [ha1, ← load_eq, hl]
  · rw [ha5, ha4, ha3, ha2]
include hA in
theorem cA2s_perm (AL AB : List ℕ) (hAe : A = AL ++ AB) (hnL : nL = AL.length)
    (hQ : 4 * Q ≤ 2 ^ w) (hT : 0 < T) (hT4 : 4 ∣ T) (hN : (A.length + n2) * T ≤ Q)
    (hst : ∀ e, key (stamp e) = key e) (hkp : ∀ e, kp e = true → tg e % 4 ≠ 0)
    (hVB : ∀ e ∈ AB.map (fun b => entAt mem b 0), realE e = true → tg e < T)
    (hc : (AB.map fun b => entAt mem b 0).countP (fun e => realE e && kp e) ≤ n2) :
    ((arr (Circuit.run (cA2s A nL d2 n2 Q T kp stamp) tp mem) d2 n2).filter realE).Perm
      (((AB.map fun b => entAt mem b 0).filter fun e => realE e && kp e).map
        (stIf stamp (A.map fun b => entAt mem b 0))) := by
  obtain ⟨_, Z, Y, hZs, hZp, hYs, hYp, hO⟩ := cA2s_run A nL d2 n2 Q T kp stamp mem hA tp
  have hV : (A.map fun b => entAt mem b 0) = (AL.map fun b => entAt mem b 0) ++ (AB.map fun b => entAt mem b 0) := by
    rw [hAe, List.map_append]
  rw [hV] at hZp ⊢
  have hN' : ((AL.map fun b => entAt mem b 0).length + (AB.map fun b => entAt mem b 0).length + n2) * T ≤ Q := by
    simp only [List.length_map]; rw [hAe, List.length_append] at hN; exact hN
  have hP := passes_perm hQ hT hT4 kp stamp hst hkp _ _ n2 hN' hVB Z hZs hZp
  rw [List.length_map, ← hnL] at hP
  have hYf := (hYp.filter realE).trans hP
  have hcY : Y.countP realE ≤ n2 := by
    rw [List.countP_eq_length_filter, hYf.length_eq, List.length_map, ← List.countP_eq_length_filter]; exact hc
  rw [← arr_take _ d2 n2 (A.length + n2) (by omega), hO, filter_take_real n2 Y hYs hcY]
  exact hYf
end run
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem arity_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).MaxArity 8 :=
  arity_append (CExt.arity_passC _ fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := glG_len (w := w) A d2 T a; omega)
    (arity_append (PerfORAM.arity_sortS _ _ _ _) (arity_append
      (fun g hg => (arity_bpC _ _ g hg).trans (by norm_num))
      (arity_append (fun g hg => (arity_fpC _ _ _ _ g hg).trans (by norm_num))
        (arity_append (fun g hg => (arity_mpC _ _ _ g hg).trans (by norm_num))
          (PerfORAM.arity_sortS _ _ _ _)))))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem pos_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    CkPos.PosAr (cA2s A nL d2 n2 Q T kp stamp) :=
  CkPos.pos_append (CkPos.pos_passC _) (CkPos.pos_append (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))
    (CkPos.pos_append (pos_bpC _ _) (CkPos.pos_append (pos_fpC _ _ _ _) (CkPos.pos_append (pos_mpC _ _ _)
      (CkPos.pos_shiftC _ _ (CkPos.pos_netC _ _ _))))))
attribute [local instance] OptCompactLib.instInhabitedWord in
theorem cost_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    (cA2s A nL d2 n2 Q T kp stamp).cost ≤
      27 * (A.length + n2) + 2 * (10 ^ 65 * 3 * (A.length + n2) * Nat.clog 2 (A.length + n2)) := by
  rw [cA2s, cost_append, cost_append, cost_append, cost_append, cost_append]
  have h1 := CExt.cost_passC ((List.range (3 * (A.length + n2))).map (glG (w := w) A d2 T))
    (B := 4) fun g hg => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hg; have := glG_len (w := w) A d2 T a; omega
  simp only [List.length_map, List.length_range] at h1
  have h2 := PerfORAM.cost_sortS (w := w) 3 (A.length + n2) d2 (fun x => x.val)
  have h3 := cost_bpC (w := w) (A.length + n2) d2
  have h4 := cost_fpC (w := w) Q T (A.length + n2) d2
  have h5 := cost_mpC (w := w) (fmP Q T nL kp stamp) (A.length + n2) d2
  unfold glC; omega
theorem addr_cA2s (A : List ℕ) (nL d2 n2 Q T : ℕ) (kp : Ent w → Bool) (stamp : Ent w → Ent w) :
    ∀ g ∈ cA2s A nL d2 n2 Q T kp stamp, ∀ i,
      (d2 ≤ g.addr i ∧ g.addr i < d2 + 3 * (A.length + n2)) ∨ ∃ b ∈ A, b ≤ g.addr i ∧ g.addr i < b + 3 := by
  intro g hg i
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨cg, hcg, hm⟩ := addr_passC hg i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcg
    rw [List.mem_range] at ha
    rcases List.mem_cons.1 hm with h | h
    · left; rw [h, glG_t]; omega
    · right; exact glG_src A d2 T a _ h
  rcases List.mem_append.1 hg with hg | hg
  · left; exact PerfORAM.addr_sortS 3 _ d2 _ (by norm_num) g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_bpC _ _ g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_fpC _ _ _ _ g hg i
  rcases List.mem_append.1 hg with hg | hg
  · left; exact addr_mpC _ _ _ g hg i
  · left; exact PerfORAM.addr_sortS 3 _ d2 _ (by norm_num) g hg i
theorem stIf_stampE (V : List (Ent w)) : stIf stampE V = mkSt V := by
  funext e; rfl
theorem realE_kpS (p : Rebuild.RPar w) (c : ℕ) : (fun e => realE e && kpS p c e) = kpS p c := by
  funext e; simp only [kpS]; cases realE e <;> rfl
theorem arr_base (m : Mem w) (xo xB n : ℕ) :
    (((List.range n).map (fun j => xB + 3 * j)).map (xo + ·)).map (fun b => entAt m b 0) = arr m (xo + xB) n := by
  rw [arr_eq_map, List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left; intro j _; simp only [Function.comp, Nat.add_assoc]
theorem vA_split (p : Rebuild.RPar w) (lvD xB : ℕ) (cD nEo : ℕ → ℕ) (c : ℕ) :
    vA p lvD xB cD nEo c = (vAdL lvD 0 (cD c)).map (p.xout + ·) ++
      ((List.range (nEo c)).map (fun j => xB + 3 * j)).map (p.xout + ·) := by
  simp only [vA, vAd, List.map_append]
theorem rcon_cA_D2s (p : Rebuild.RPar w) (L lvD xB d2 Q T : ℕ) (cD nEo n2 : ℕ → ℕ) (hx0 : p.xa0 = 0)
    (X : ℕ → PerfORAM.EmbedR.Circ w)
    (hA : ∀ c, p.cA c = cA2s (vA p lvD xB cD nEo c) (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kpS p c) stampE ++ X c)
    (hfr : ∀ c, ∀ b ∈ vA p lvD xB cD nEo c, b + 3 ≤ d2 ∨ d2 + 3 * ((vA p lvD xB cD nEo c).length + n2 c) ≤ b)
    (hX : ∀ c, ∀ g ∈ X c, ∀ i, ¬ (d2 ≤ g.addr i ∧ g.addr i < d2 + 3 * n2 c))
    (hQ : 4 * Q ≤ 2 ^ w) (hT : 0 < T) (hT4 : 4 ∣ T) (hLT : 8 * L ≤ T)
    (hN : ∀ c, ((vA p lvD xB cD nEo c).length + n2 c) * T ≤ Q) :
    ∀ c (t : Circuit.Tape (p.cA c)) (m : Mem w),
      (arr m (p.xout + xB) (nEo c)).countP (kpS p c) ≤ n2 c →
      (∀ e ∈ arr m (p.xout + xB) (nEo c), realE e = true → (e 1).val < 8 * L) →
      ((arr (Circuit.run (p.cA c) t m) d2 (n2 c)).filter realE).Perm
        (((arr m (p.xout + xB) (nEo c)).filter (kpS p c)).map
          (mkSt (dview (fun b => m (p.xout + b - p.xa0)) lvD (cD c) (p.xa0 + xB) (nEo c)))) := by
  intro c t m hc htg
  set A := vA p lvD xB cD nEo c with hAd
  set C2 := cA2s A (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kpS p c) stampE
  have key : ∀ (cc : Circuit (OblivRAM.Word w)) (he : cc = C2 ++ X c) (t : Circuit.Tape cc),
      arr (Circuit.run cc t m) d2 (n2 c) =
        arr (Circuit.run C2 ((OptShuffleAux.tapeAppend _ _ (he ▸ t)).1) m) d2 (n2 c) := by
    intro cc he t; subst he
    rw [OptShuffleAux.run_append]
    apply Dict.arr_congr
    intro x hx1 hx2
    exact (PRun.run_frame (fun a => d2 ≤ a ∧ a < d2 + 3 * n2 c) (X c) (hX c) _ _ _ (fun _ _ => rfl)).2 x ⟨hx1, hx2⟩
  rw [key (p.cA c) (hA c) t]
  have hAB := arr_base m p.xout xB (nEo c)
  have hP := cA2s_perm A (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kpS p c) stampE m (hfr c)
    ((OptShuffleAux.tapeAppend _ _ (hA c ▸ t)).1) ((vAdL lvD 0 (cD c)).map (p.xout + ·))
    (((List.range (nEo c)).map (fun j => xB + 3 * j)).map (p.xout + ·)) (vA_split p lvD xB cD nEo c)
    (List.length_map _).symm hQ hT hT4 (hN c) key_stampE
    (fun e h => by simp only [kpS, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2)
    (fun e he hr => by rw [hAB] at he; exact lt_of_lt_of_le (htg e he hr) hLT)
    (by rw [hAB, realE_kpS]; exact hc)
  rw [hAB, realE_kpS, stIf_stampE] at hP
  have hV : (A.map fun b => entAt m b 0) =
      dview (fun b => m (p.xout + b - p.xa0)) lvD (cD c) (p.xa0 + xB) (nEo c) := by
    rw [hx0, Nat.zero_add, dview_img]; rfl
  rw [hV] at hP
  exact hP
theorem rcon_cA_D1s (p : Rebuild.RPar w) (lvD xB d2 W d1 Q T : ℕ) (cD nEo n2 : ℕ → ℕ)
    (kp : ℕ → Ent w → Bool) (hx0 : p.xa0 = 0)
    (hA : ∀ c, p.cA c = cA2s (vA p lvD xB cD nEo c) (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kp c) stampE ++
      cA1c (vA p lvD xB cD nEo c) W d1 (drpS p c))
    (hL : ∀ c, A1Lay (vA p lvD xB cD nEo c) W d1)
    (hfr : ∀ c, ∀ b ∈ vA p lvD xB cD nEo c, b + 3 ≤ d2 ∨ d2 + 3 * ((vA p lvD xB cD nEo c).length + n2 c) ≤ b)
    (hw : 1 ≤ w) (hn : ∀ c, 2 * (vA p lvD xB cD nEo c).length + 1 < 2 ^ w) :
    ∀ c (t : Circuit.Tape (p.cA c)) (m : Mem w),
      DistinctKeys (readArrAt d1 (vA p lvD xB cD nEo c).length (Circuit.run (p.cA c) t m)) ∧
      ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 →
        findKey (readArrAt d1 (vA p lvD xB cD nEo c).length (Circuit.run (p.cA c) t m)) k =
          ((dview (fun b => m (p.xout + b - p.xa0)) lvD (cD c) (p.xa0 + xB) (nEo c)).find? (fk k.val)).bind
            fun e => if drpS p c e = true then none else some (e 2) := by
  intro c t m
  obtain ⟨t₁, t₂, e⟩ := run_split (hA c) t m
  rw [e]
  set m' := Circuit.run (cA2s (vA p lvD xB cD nEo c) (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kp c) stampE) t₁ m
  have hf := (cA2s_run (vA p lvD xB cD nEo c) (vAdL lvD 0 (cD c)).length d2 (n2 c) Q T (kp c) stampE m (hfr c) t₁).1
  have hV : (vA p lvD xB cD nEo c).map (fun b => entAt m' b 0) = (vA p lvD xB cD nEo c).map (fun b => entAt m b 0) := by
    apply List.map_congr_left; intro b hb; funext i
    simp only [entAt]
    have := hfr c b hb; have := i.2
    exact hf _ (by omega)
  obtain ⟨h1, h2⟩ := cA1c_D1 (vA p lvD xB cD nEo c) W d1 (drpS p c) (hL c) m' t₂ hw (hn c)
  refine ⟨h1, fun k hk => ?_⟩
  rw [h2 k hk, hV, vA, ← dview_img, hx0, Nat.zero_add]
end Headline.CircAS
end
section
set_option autoImplicit false
namespace Headline.RInst
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr Headline.Access Headline.Rebuild Headline.GRun Headline.HSched Headline.Inst
variable {w : ℕ}
theorem vAdL_bound : ∀ (n i c : ℕ), ∀ b ∈ CircA1.vAdL n i c, b + 3 ≤ lA (i + n)
  | 0, i, c, b, hb => by simp [CircA1.vAdL] at hb
  | n + 1, i, c, b, hb => by
    simp only [CircA1.vAdL, List.mem_append] at hb
    rcases hb with hb | hb
    · split_ifs at hb
      · simp only [List.mem_map, List.mem_range] at hb
        obtain ⟨j, hj, rfl⟩ := hb
        have h1 := lA_succ i
        have h2 := lA_mono (show i + 1 ≤ i + (n + 1) by omega)
        rw [sA_eq] at h1
        omega
      · simp at hb
    · have := vAdL_bound n (i + 1) (c / 2) b hb
      rw [show i + 1 + n = i + (n + 1) by omega] at this
      exact this
theorem vA_bound (p : RPar w) (lv xB : ℕ) (cD nEo : ℕ → ℕ) (c : ℕ) (h : lA lv ≤ xB) :
    ∀ b ∈ CircA1.vA p lv xB cD nEo c, p.xout ≤ b ∧ b + 3 ≤ p.xout + xB + 3 * nEo c := by
  intro b hb
  simp only [CircA1.vA, CircA1.vAd, List.mem_map, List.mem_append, List.mem_range] at hb
  obtain ⟨v, hv, rfl⟩ := hb
  rcases hv with hv | ⟨j, hj, rfl⟩
  · have := vAdL_bound lv 0 (cD c) v hv
    rw [Nat.zero_add] at this
    omega
  · omega
section mk
variable (I : IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ)
variable (hC : AccC)
theorem lA_bB : lA I.lv ≤ I.bB := lA_mono (Nat.le_succ _)
theorem vAI_bound (c : ℕ) : ∀ b ∈ vAI I nT n2 m₁ m₂ c, I.zb ≤ b ∧ b + 3 ≤ I.zb + I.bB + 3 * (n2 + m₁ + m₂) := by
  intro b hb
  have h := vA_bound _ I.lv I.bB (cD I) (nEo I n2 m₁ m₂) c (lA_bB I) b hb
  have := nEo_le I n2 m₁ m₂ c
  exact ⟨h.1, by have := h.2; change b + 3 ≤ I.zb + I.bB + 3 * nEo I n2 m₁ m₂ c at this; omega⟩
theorem cOff_eq : ∀ i, (mkI I nT n2 m₁ m₂ hC).cOff i = (mkZ I nT n2 m₁ m₂).cOff i
  | 0 => rfl
  | i + 1 => by simp only [IPar.cOff]; rw [cOff_eq i]; rfl
theorem cbase_eq : (mkI I nT n2 m₁ m₂ hC).toA.cbase = (mkZ I nT n2 m₁ m₂).toA.cbase := by
  funext i; show (mkI I nT n2 m₁ m₂ hC).cOff i + 990 = (mkZ I nT n2 m₁ m₂).cOff i + 990
  rw [cOff_eq]
theorem cB_eq (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.cB c =
    CircBS.cBs hC.orp hC.multi hC.cmp hC.rd
      (CircBS.blk (n1 I nT n2 m₁ m₂ c) nT (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (CircBS.blk (aD1 I n2 m₁ m₂) (mkI I nT n2 m₁ m₂ hC).toA.cbase
        (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (CircBS.xsF (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR c))
      (aWb I n2 m₁ m₂) (aQb I nT n2 m₁ m₂)
      ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c))
      ((mkI I nT n2 m₁ m₂ hC).toA.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) (nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) := by
  rw [cbase_eq]; rfl
theorem cC_eq (c : ℕ) : (mkI I nT n2 m₁ m₂ hC).toR.cC c =
    CircC.cCc (aD2 I n2 m₁ m₂) n2 ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c) +
      3 * nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) ((mkI I nT n2 m₁ m₂ hC).toR.tj c) m₁ m₂
      (mkI I nT n2 m₁ m₂ hC).toR.src := by
  rw [cbase_eq]; rfl
variable {I nT n2 m₁ m₂}
theorem a1lay (h : RHy I nT n2 m₁ m₂) (c : ℕ) :
    CircA1.A1Lay (vAI I nT n2 m₁ m₂ c) (aW1 I n2 m₁ m₂) (aD1 I n2 m₁ m₂) := by
  have hx := h.hxn
  have hn := n1_le I nT n2 m₁ m₂ c
  unfold n1 at hn
  refine ⟨fun b hb => Or.inl ?_, fun b hb => Or.inl ?_, Or.inl ?_⟩
  · have := (vAI_bound I nT n2 m₁ m₂ c b hb).2; unfold aW1 aD2; omega
  · have := (vAI_bound I nT n2 m₁ m₂ c b hb).2; unfold aD1 aW1 aD2; omega
  · unfold aD1; omega
theorem clay (c : ℕ) :
    CircC.CLay (aD2 I n2 m₁ m₂) n2 ((mkI I nT n2 m₁ m₂ hC).toA.cbase ((mkI I nT n2 m₁ m₂ hC).toR.tj c) +
      3 * nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c)) m₁ m₂ (mkI I nT n2 m₁ m₂ hC).toR.src := by
  have hq := cbase_ge I nT n2 m₁ m₂ hC ((mkI I nT n2 m₁ m₂ hC).toR.tj c)
  have e : (mkI I nT n2 m₁ m₂ hC).toR.src = I.zb + I.nX := rfl
  rw [e]
  refine ⟨Or.inr ?_, Or.inr ?_⟩
  · unfold aD2; omega
  · unfold aQb aWb aD1 aW1 aD2 at hq; omega
noncomputable def rcon (h : RHy I nT n2 m₁ m₂) : Contr.RCon (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR m₁ m₂ where
  nT := nT
  lvD := I.lv
  cD := cD I
  xB := I.bB
  nEo := nEo I n2 m₁ m₂
  nE := fun _ => n2 + m₁ + m₂
  hnB := fun _ => rfl
  d1 := aD1 I n2 m₁ m₂
  n1 := n1 I nT n2 m₁ m₂
  d2 := aD2 I n2 m₁ m₂
  n2 := fun _ => n2
  hn2 := fun _ => h.hn2
  cA_D2 := CircAS.rcon_cA_D2s (mkI I nT n2 m₁ m₂ hC).toR I.K I.lv I.bB (aD2 I n2 m₁ m₂) (qQ I n2 m₁ m₂) (tT I)
    (cD I) (nEo I n2 m₁ m₂) (fun _ => n2) rfl
    (fun c => CircA1.cA1c (vAI I nT n2 m₁ m₂ c) (aW1 I n2 m₁ m₂) (aD1 I n2 m₁ m₂)
      (drpS (mkZ I nT n2 m₁ m₂).toR c)) (fun _ => rfl) (fun c b hb => Or.inl (by
      have := (vAI_bound I nT n2 m₁ m₂ c b hb).2; have := h.hxn; unfold aD2; omega)) (by
      intro c g hg i hi
      have hx := h.hxn
      have hn := n1_le I nT n2 m₁ m₂ c
      unfold n1 at hn
      rcases CircA1.addr_cA1c _ _ _ _ g hg i with h1 | h1 | ⟨b, hb, h1⟩
      · unfold aW1 at h1; omega
      · unfold aD1 aW1 at h1; omega
      · have := (vAI_bound I nT n2 m₁ m₂ c b hb).2; unfold aD2 at hi; omega)
    (h.hQ) (by unfold tT; omega) (⟨2 * (I.K + 1), by unfold tT; ring⟩) (by unfold tT; omega) (fun c => by
      have := n1_le I nT n2 m₁ m₂ c
      have e : (CircA1.vA (mkI I nT n2 m₁ m₂ hC).toR I.lv I.bB (cD I) (nEo I n2 m₁ m₂) c).length =
        n1 I nT n2 m₁ m₂ c := rfl
      rw [e]; unfold qQ; exact Nat.mul_le_mul_right _ (by omega))
  cA_D1 := CircAS.rcon_cA_D1s (mkI I nT n2 m₁ m₂ hC).toR I.lv I.bB (aD2 I n2 m₁ m₂) (aW1 I n2 m₁ m₂)
    (aD1 I n2 m₁ m₂) (qQ I n2 m₁ m₂) (tT I) (cD I) (nEo I n2 m₁ m₂) (fun _ => n2)
    (fun c => kpS (mkZ I nT n2 m₁ m₂).toR c) rfl (fun _ => rfl)
    (a1lay (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) h)
    (fun c b hb => Or.inl (by
      have := (vAI_bound I nT n2 m₁ m₂ c b hb).2; have := h.hxn; unfold aD2; omega))
    h.hw (fun c => by
      have := n1_le I nT n2 m₁ m₂ c; have := h.hnV
      have e : (CircA1.vA (mkI I nT n2 m₁ m₂ hC).toR I.lv I.bB (cD I) (nEo I n2 m₁ m₂) c).length =
        n1 I nT n2 m₁ m₂ c := rfl
      omega)
  cB_load := CircBS.rcon_cBs_load hC.orp hC.multi hC.cmp hC.rd (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR
    nT (aD1 I n2 m₁ m₂) (n1 I nT n2 m₁ m₂) (fun c => CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (xsI I nT n2 m₁ m₂ hC c))
    (aWb I n2 m₁ m₂) (aQb I nT n2 m₁ m₂) (cB_eq I nT n2 m₁ m₂ hC) h.hT (bsl hC h)
  cC_B := CircC.rcon_cC_B (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR nT (fun _ => n2)
    (fun _ => n2 + m₁ + m₂) (aD2 I n2 m₁ m₂) (cC_eq I nT n2 m₁ m₂ hC) (fun _ => rfl) (clay hC)
  cC_perm := CircC.rcon_cC_perm (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR nT (fun _ => n2)
    (fun _ => n2 + m₁ + m₂) (aD2 I n2 m₁ m₂) (cC_eq I nT n2 m₁ m₂ hC) (fun _ => rfl) (clay hC)
theorem cok_ofK {cc : PerfORAM.EmbedR.Circ w} (hk : CircBS.OkC cc) (hw : 18 < 2 ^ w)
    (hc : cc.cost < 2 ^ w * 2 ^ w) : COk cc :=
  ⟨lt_of_le_of_lt (CkPos.length_le_cost _ hk.2.2) hc, fun g hg => (hk.1 g hg).trans (by norm_num),
    hk.2.1, fun g hg => by have := hk.1 g hg; omega⟩
theorem cok_of {cc : PerfORAM.EmbedR.Circ w} (hd : cc.Deterministic) (ha : cc.MaxArity 8)
    (hp : CkPos.PosAr cc) (hw : 18 < 2 ^ w) (hc : cc.cost < 2 ^ w * 2 ^ w) : COk cc :=
  ⟨lt_of_le_of_lt (CkPos.length_le_cost _ hp) hc, fun g hg => (ha g hg).trans (by norm_num),
    fun g hg => by rw [hd g hg]; exact Nat.one_le_two_pow, fun g hg => by have := ha g hg; omega⟩
theorem sortCost_mono {a b : ℕ} (h : a ≤ b) :
    12 * a + 10 ^ 65 * 3 * a * Nat.clog 2 a ≤ 12 * b + 10 ^ 65 * 3 * b * Nat.clog 2 b := by
  have h1 := Nat.clog_mono_right 2 h
  have h2 : 10 ^ 65 * 3 * a * Nat.clog 2 a ≤ 10 ^ 65 * 3 * b * Nat.clog 2 b :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h1
  omega
variable (I nT n2 m₁ m₂) in
def fA : ℕ :=
  (27 * (nV I (n2 + m₁ + m₂) + n2) +
    2 * (10 ^ 65 * 3 * (nV I (n2 + m₁ + m₂) + n2) * Nat.clog 2 (nV I (n2 + m₁ + m₂) + n2))) +
    (12 * nV I (n2 + m₁ + m₂) + 10 ^ 65 * 3 * nV I (n2 + m₁ + m₂) * Nat.clog 2 (nV I (n2 + m₁ + m₂)) +
      21 * nV I (n2 + m₁ + m₂))
variable (I nT n2 m₁ m₂) in
def fB : ℕ := 4 * qS I nT (n2 + m₁ + m₂) + 15 * nBA I nT (n2 + m₁ + m₂) + 2 * ∑ i ∈ Finset.range I.K, I.cSp i +
  12 * ∑ i ∈ Finset.range I.K, nT i + 3 * nV I (n2 + m₁ + m₂)
variable (I nT n2 m₁ m₂) in
def fC : ℕ := 9 * (n2 + m₁ + m₂) + 10 ^ 65 * 3 * (n2 + m₁ + m₂) * Nat.clog 2 (n2 + m₁ + m₂) + 6 * (n2 + m₁ + m₂)
variable (I nT n2 m₁ m₂) in
theorem cA_props (c : ℕ) : ((mkI I nT n2 m₁ m₂ hC).toR.cA c).Deterministic ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cA c).MaxArity 8 ∧ CkPos.PosAr ((mkI I nT n2 m₁ m₂ hC).toR.cA c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cA c).cost ≤ fA I n2 m₁ m₂ := by
  refine ⟨OptCompactLib.det_append (CircAS.det_cA2s _ _ _ _ _ _ _ _) (CircA1.det_cA1c _ _ _ _),
    OptCompactLib.arity_append (CircAS.arity_cA2s _ _ _ _ _ _ _ _) (CircA1.arity_cA1c _ _ _ _),
    CkPos.pos_append (CircAS.pos_cA2s _ _ _ _ _ _ _ _) (CircA1.pos_cA1c _ _ _ _), ?_⟩
  show OblivCircuit.Circuit.cost (_ ++ _) ≤ _
  rw [OptCompactLib.cost_append]
  have h1 := CircAS.cost_cA2s (w := w) (vAI I nT n2 m₁ m₂ c) (CircA1.vAdL I.lv 0 (cD I c)).length (aD2 I n2 m₁ m₂) n2
    (qQ I n2 m₁ m₂) (tT I) (kpS (mkZ I nT n2 m₁ m₂).toR c) stampE
  have h2 := CircA1.cost_cA1c (w := w) (vAI I nT n2 m₁ m₂ c) (aW1 I n2 m₁ m₂) (aD1 I n2 m₁ m₂)
    (drpS (mkZ I nT n2 m₁ m₂).toR c)
  have hn := n1_le I nT n2 m₁ m₂ c
  unfold n1 at hn
  have hle : (vAI I nT n2 m₁ m₂ c).length + n2 ≤ nV I (n2 + m₁ + m₂) + n2 := by omega
  have h3 : 10 ^ 65 * 3 * ((vAI I nT n2 m₁ m₂ c).length + n2) * Nat.clog 2 ((vAI I nT n2 m₁ m₂ c).length + n2) ≤
      10 ^ 65 * 3 * (nV I (n2 + m₁ + m₂) + n2) * Nat.clog 2 (nV I (n2 + m₁ + m₂) + n2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) (Nat.clog_mono_right 2 hle)
  have h4 := sortCost_mono (show (vAI I nT n2 m₁ m₂ c).length ≤ nV I (n2 + m₁ + m₂) by omega)
  unfold fA; omega
variable (I nT n2 m₁ m₂) in
theorem cB_props (h : RHy I nT n2 m₁ m₂) (c : ℕ) : CircBS.OkC ((mkI I nT n2 m₁ m₂ hC).toR.cB c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cB c).cost ≤ fB I nT n2 m₁ m₂ := by
  rw [cB_eq]
  have hL := bsl hC h c
  obtain ⟨hok, hc⟩ := CircBS.cBs_props hC.orp hC.multi hC.cmp hC.rd _ _ _ _ _ _ _ _ hL.hS hL.hnT
  refine ⟨hok, hc.trans ?_⟩
  have ht := tj_lt hC h c
  have h1 : (mkI I nT n2 m₁ m₂ hC).toA.cSp ((mkI I nT n2 m₁ m₂ hC).toR.tj c) ≤ ∑ i ∈ Finset.range I.K, I.cSp i :=
    Finset.single_le_sum (f := I.cSp) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ht)
  have h2 : nT ((mkI I nT n2 m₁ m₂ hC).toR.tj c) ≤ ∑ i ∈ Finset.range I.K, nT i :=
    Finset.single_le_sum (f := nT) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ht)
  have hz := sz_le hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) c
  have hq := bq_le hC h c
  have hr : ∑ i, CircBS.blk (3 * nV I (n2 + m₁ + m₂)) I.cSp (xsI I nT n2 m₁ m₂ hC c) i ≤
      3 * nV I (n2 + m₁ + m₂) + ∑ i ∈ Finset.range I.K, I.cSp i := by
    rw [CircBS.sum_blk]; have := xs_sum hC (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) I.cSp c; omega
  unfold CircBS.costS fB
  unfold CircBS.Bq at hq ⊢
  simp only [xsI] at hr hz hq ⊢
  omega
variable (I nT n2 m₁ m₂) in
theorem cC_props (c : ℕ) : ((mkI I nT n2 m₁ m₂ hC).toR.cC c).Deterministic ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cC c).MaxArity 8 ∧ CkPos.PosAr ((mkI I nT n2 m₁ m₂ hC).toR.cC c) ∧
    ((mkI I nT n2 m₁ m₂ hC).toR.cC c).cost ≤ fC n2 m₁ m₂ := by
  rw [cC_eq]
  exact ⟨CircC.det_cCc _ _ _ _ _ _ _, CircC.arity_cCc _ _ _ _ _ _ _, CircC.pos_cCc _ _ _ _ _ _ _,
    CircC.cost_cCc _ _ _ _ _ _ _⟩
theorem cok_all (h : RHy I nT n2 m₁ m₂) (hw : 18 < 2 ^ w) (hA : fA I n2 m₁ m₂ < 2 ^ w * 2 ^ w)
    (hB : fB I nT n2 m₁ m₂ < 2 ^ w * 2 ^ w) (hCc : fC n2 m₁ m₂ < 2 ^ w * 2 ^ w) (c : ℕ) :
    COk ((mkI I nT n2 m₁ m₂ hC).cA c) ∧ COk ((mkI I nT n2 m₁ m₂ hC).cB c) ∧
      COk ((mkI I nT n2 m₁ m₂ hC).cC c) := by
  show COk ((mkI I nT n2 m₁ m₂ hC).toR.cA c) ∧ COk ((mkI I nT n2 m₁ m₂ hC).toR.cB c) ∧
    COk ((mkI I nT n2 m₁ m₂ hC).toR.cC c)
  obtain ⟨a1, a2, a3, a4⟩ := cA_props I nT n2 m₁ m₂ hC c
  obtain ⟨b1, b4⟩ := cB_props I nT n2 m₁ m₂ hC h c
  obtain ⟨c1, c2, c3, c4⟩ := cC_props I nT n2 m₁ m₂ hC c
  exact ⟨cok_of a1 a2 a3 hw (by omega), cok_ofK b1 hw (by omega), cok_of c1 c2 c3 hw (by omega)⟩
end mk
end Headline.RInst
end
section
set_option autoImplicit false
namespace Headline.HInst
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (CP CX CB cCL cCE cCB : ℕ → ℕ)
include h in
theorem K_le_N : 8 * KK N lam ≤ 2 ^ w := by
  have h1 := two_mul_le_pow (LL N - 1)
  have h2 := N_gt h; have h3 := L_ge h; have := h.hNw
  have : KK N lam ≤ LL N := by unfold KK; omega
  omega
end inst
end Headline.HInst
end
section
set_option autoImplicit false
namespace Headline.HBud
open OblivRAM OblivRAMLib Headline.Dict Headline.Inst Headline.RInst Headline.HInst Headline.Rebuild Headline.GRun Headline.HSched
section bud
variable (w N lam : ℕ)
theorem budP_lt (c : ℕ) : budP w N lam c < 2 ^ w * 2 ^ w := by
  have : 0 < 2 ^ w * 2 ^ w := Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)
  exact lt_of_le_of_lt (min_le_left _ _) (by omega)
theorem cCB_ge (i : ℕ) :
    (2 ^ 1140 * (nTv N lam i : ℝ) * (1 + (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2)) ≤
      (cCBv N lam i : ℝ) := Nat.le_ceil _
theorem cCB_le (i : ℕ) (hl : 1 ≤ ell lam) :
    cCBv N lam i ≤ 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) + 1 := by
  unfold cCBv
  have h1 : (1 : ℝ) ≤ (ell lam : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (ell lam : ℝ) := by exact_mod_cast hl
    nlinarith
  have h2 : (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2 ≤ (Nat.clog 2 (nTv N lam i) : ℝ) :=
    div_le_self (Nat.cast_nonneg _) h1
  have h3 : (2 ^ 1140 * (nTv N lam i : ℝ) * (1 + (Nat.clog 2 (nTv N lam i) : ℝ) / (ell lam : ℝ) ^ 2)) ≤
      ((2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 := Nat.ceil_le.2 h3
  omega
end bud
section num
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem w_big : 2 ^ 1200 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by have := w_ge h; omega)
omit h in
theorem clog_le_w {n : ℕ} (hn : n ≤ 2 ^ w) : Nat.clog 2 n ≤ w := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]; exact hn
omit h in
theorem nT_leN (i : ℕ) : nTv N lam i ≤ N := min_le_right _ _
theorem ell_pos : 1 ≤ ell lam := by
  unfold ell
  have := h.hlam
  have : Nat.log 2 (2 ^ 16) ≤ Nat.log 2 lam := Nat.log_mono_right this
  rw [Nat.log_pow (by norm_num)] at this; omega
theorem w_small : 2 ^ 1200 * (w + 2) ≤ 2 ^ w := by
  have hw := w_ge h
  have h1 : w + 2 ≤ 2 ^ (w - 1200) := by
    have h2 : 2 * (w - 1200) ≤ 2 ^ (w - 1200) := two_mul_le_pow _
    omega
  have e : 2 ^ w = 2 ^ 1200 * 2 ^ (w - 1200) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [e]; exact Nat.mul_le_mul_left _ h1
theorem cCB_lt (i : ℕ) : cCBv N lam i < 2 ^ w * 2 ^ w := by
  have h1 := cCB_le N lam i (ell_pos h)
  have hn := nT_leN (N := N) (lam := lam) i
  have hN := h.hNw
  have hc : Nat.clog 2 (nTv N lam i) ≤ w := clog_le_w (by omega)
  have hs := w_small h
  have : 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) + 1 < 2 ^ w * 2 ^ w := by
    have e : 2 ^ 1140 * nTv N lam i * (1 + Nat.clog 2 (nTv N lam i)) =
        nTv N lam i * (2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i))) := by ring
    have h2 : 2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i)) ≤ 2 ^ 1200 * (w + 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by omega)
    have h3 : nTv N lam i * (2 ^ 1140 * (1 + Nat.clog 2 (nTv N lam i))) ≤ (2 ^ w / 32) * 2 ^ w :=
      Nat.mul_le_mul (by omega) (h2.trans hs)
    have h4 : (2 ^ w / 32) * 2 ^ w + 1 < 2 ^ w * 2 ^ w := by
      have hp : 2 ^ 1200 ≤ 2 ^ w := w_big h
      generalize 2 ^ w = X at hp ⊢
      have h5 : 32 ≤ X := le_trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 5 ≤ 1200 by norm_num)) hp
      have : X / 32 + 1 ≤ X := by omega
      have h6 := Nat.mul_le_mul_right X this
      rw [Nat.add_mul, Nat.one_mul] at h6
      omega
    omega
  omega
end num
section circ
variable {w N lam : ℕ} (h : Hard w N lam)
include h
theorem sortC_le {n : ℕ} (hn : n ≤ 2 ^ w) :
    45 * n + 10 ^ 65 * 3 * n * Nat.clog 2 n ≤ n * 2 ^ w := by
  have hc := clog_le_w (w := w) hn
  have hs := w_small h
  have h1 : 10 ^ 65 * 3 ≤ 2 ^ 1200 := by
    calc 10 ^ 65 * 3 ≤ 2 ^ 220 := by norm_num
      _ ≤ 2 ^ 1200 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h45 : 45 ≤ 2 ^ 1200 := le_trans (by norm_num) h1
  generalize 2 ^ 1200 = B at *
  generalize 2 ^ w = X at *
  generalize Nat.clog 2 n = k at *
  have : 10 ^ 65 * 3 * n * k ≤ B * n * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  have : B * n * k ≤ B * n * w := Nat.mul_le_mul_left _ hc
  have : 45 * n ≤ B * n := Nat.mul_le_mul_right _ h45
  have e : n * (B * (w + 2)) = B * n * w + 2 * (B * n) := by ring
  have : 45 * n + B * n * k ≤ n * (B * (w + 2)) := by omega
  have : n * (B * (w + 2)) ≤ n * X := Nat.mul_le_mul_left _ hs
  omega
end circ
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
include h
theorem nV_le : nV (bI hX hC h) (EE N lam) ≤ 2 * 2 ^ (LL N - 1) := by
  have h1 := pl0_lt h; have h2 := E_small h
  show 2 ^ (l0 lam + 1) + EE N lam ≤ _
  rw [pow_succ]; omega
theorem nBA_le : nBA (bI hX hC h) (nTv N lam) (EE N lam) ≤ 5 * N := by
  have h1 := nV_le hX hC h; have h2 := sum_nT h; have h3 := N_gt h
  show nV (bI hX hC h) (EE N lam) + ∑ i ∈ Finset.range (KK N lam), nTv N lam i ≤ _
  omega
theorem n2_le : n2v N lam + mS lam + mS lam ≤ 2 ^ (LL N - 1) := by
  have := E_small h; unfold EE at this; omega
theorem fA_lt : fA (bI hX hC h) (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h1 := nV_le hX hC h; have h2 := n2_le h; have h3 := N_gt h; have h4 := h.hNw
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 ^ w := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  have he : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) + n2v N lam ≤ 2 ^ w := by
    show nV (bI hX hC h) (EE N lam) + _ ≤ _; omega
  have s1 := sortC_le h hv
  have s2 := sortC_le h he
  have hsum : 2 * (nV (bI hX hC h) (n2v N lam + mS lam + mS lam) + n2v N lam) +
      nV (bI hX hC h) (n2v N lam + mS lam + mS lam) < 2 ^ w := by
    show 2 * (nV (bI hX hC h) (EE N lam) + _) + nV (bI hX hC h) (EE N lam) < _; omega
  unfold fA
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  generalize v + n2v N lam = e at *
  generalize 2 ^ w = X at *
  have : (2 * e + v) * X < X * X := Nat.mul_lt_mul_of_pos_right hsum (by omega)
  nlinarith
theorem fC_lt : fC (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h2 := n2_le h; have h3 := N_gt h; have h4 := h.hNw
  have he : n2v N lam + mS lam + mS lam ≤ 2 ^ w := by omega
  have s := sortC_le h he
  have hl : n2v N lam + mS lam + mS lam < 2 ^ w := by omega
  unfold fC
  generalize n2v N lam + mS lam + mS lam = e at *
  generalize 2 ^ w = X at *
  have : e * X < X * X := Nat.mul_lt_mul_of_pos_right hl (by omega)
  nlinarith
theorem sum_cSp : ∑ i ∈ Finset.range (KK N lam), cSpv N lam i ≤ 2 ^ 1142 * N := by
  have h1 := sum_nT h
  have h2 := E_small h; have h3 := N_gt h
  have e : ∑ i ∈ Finset.range (KK N lam), cSpv N lam i =
      (2 ^ 1140 + 3) * ∑ i ∈ Finset.range (KK N lam), nTv N lam i + KK N lam * (3 * (mS lam + mS lam)) := by
    unfold cSpv; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_range, smul_eq_mul, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  have hK : KK N lam * (3 * (mS lam + mS lam)) ≤ EE N lam * 3 := by
    unfold EE n2v; nlinarith
  rw [e]
  have h5 : (2 ^ 1140 + 3) * ∑ i ∈ Finset.range (KK N lam), nTv N lam i ≤ (2 ^ 1140 + 3) * (3 * N) :=
    Nat.mul_le_mul_left _ h1
  have h6 : (2 ^ 1140 + 3) * (3 * N) + 3 * N ≤ 2 ^ 1142 * N := by
    have e4 : 2 ^ 1142 = 2 ^ 1140 * 4 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    have hq : 12 ≤ 2 ^ 1140 := le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ 1140 by norm_num))
    rw [e4]
    generalize 2 ^ 1140 = q at *
    have h7 := Nat.mul_le_mul_right N hq
    have e5 : (q + 3) * (3 * N) + 3 * N = 3 * (q * N) + 12 * N := by ring
    have e6 : q * 4 * N = 4 * (q * N) := by ring
    omega
  omega
omit hX hC in
theorem K_le_w : KK N lam ≤ w := by
  have := h.hNw
  have hL : LL N ≤ w := by unfold LL; exact clog_le_w (by omega)
  unfold KK; omega
omit hX hC in
theorem sumW_le : ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i ≤ w * (3 * N) := by
  calc ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i
      ≤ ∑ i ∈ Finset.range (KK N lam), w * nTv N lam i :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := K_le_w h; omega)
    _ = w * ∑ i ∈ Finset.range (KK N lam), nTv N lam i := by rw [Finset.mul_sum]
    _ ≤ w * (3 * N) := Nat.mul_le_mul_left _ (sum_nT h)
theorem qS_le : qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) ≤ 2 ^ 1008 * (N * (w + 2)) := by
  have h1 := nBA_le hX hC h; have hv0 := nV_le hX hC h; have h3 := N_gt h; have h4 := h.hNw
  have hK := K_le_w h; have hW := sumW_le h
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 * N := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  have hcl : Nat.clog 2 (nV (bI hX hC h) (n2v N lam + mS lam + mS lam)) ≤ w := clog_le_w (by omega)
  have hA : nBA (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) ≤ 5 * N := h1
  unfold qS
  have eK : (bI hX hC h).K = KK N lam := rfl
  rw [eK]
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  generalize nBA (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) = A at *
  generalize Nat.clog 2 v = l at *
  generalize ∑ i ∈ Finset.range (KK N lam), (KK N lam - i) * nTv N lam i = S at *
  generalize KK N lam = K at *
  have t1 : v * (l + 1) ≤ 2 * N * (w + 1) := Nat.mul_le_mul hv (by omega)
  have t2 : (K + 1) * v ≤ (w + 1) * (2 * N) := Nat.mul_le_mul (by omega) hv
  have e1 : 2 ^ 1003 * 3 * v * (l + 1) = 2 ^ 1003 * 3 * (v * (l + 1)) := by ring
  have e8 : (2 : ℕ) ^ 1008 = 2 ^ 1003 * 32 := by rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]
  have e2 : (2 : ℕ) ^ 1003 = 2 ^ 1000 * 8 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  have e3 : (2 : ℕ) ^ 1002 = 2 ^ 1000 * 4 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
  rw [e1, e8, e3, e2]
  generalize (2 : ℕ) ^ 1000 = q at *
  have u1 := Nat.mul_le_mul_left (q * 8 * 3) t1
  have u2 := Nat.mul_le_mul_left (q * 8 * 3) (Nat.add_le_add t2 hW)
  have u3 := Nat.mul_le_mul_left (q * 3) hA
  have u4 := Nat.mul_le_mul_left (q * 4 * 3) hA
  have kq : q * N * (168 * w + 171) ≤ q * N * (256 * w + 512) := Nat.mul_le_mul_left _ (by omega)
  have key : q * 8 * 3 * (2 * N * (w + 1)) + q * 8 * 3 * ((w + 1) * (2 * N) + w * (3 * N)) + q * 3 * (5 * N) +
      q * 4 * 3 * (5 * N) ≤ q * 8 * 32 * (N * (w + 2)) := by
    have : q * 8 * 3 * (2 * N * (w + 1)) + q * 8 * 3 * ((w + 1) * (2 * N) + w * (3 * N)) + q * 3 * (5 * N) +
      q * 4 * 3 * (5 * N) = q * N * (168 * w + 171) := by ring
    have : q * 8 * 32 * (N * (w + 2)) = q * N * (256 * w + 512) := by ring
    omega
  omega
theorem fB_lt : fB (bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) < 2 ^ w * 2 ^ w := by
  have h1 := nBA_le hX hC h; have h2 := sum_cSp h; have h3 := sum_nT h; have h4 := h.hNw
  have hq := qS_le hX hC h; have hws := w_small h; have hv0 := nV_le hX hC h; have h5 := N_gt h
  have hv : nV (bI hX hC h) (n2v N lam + mS lam + mS lam) ≤ 2 * N := by
    show nV (bI hX hC h) (EE N lam) ≤ _; omega
  unfold fB
  show 4 * qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) +
    15 * nBA (bI hX hC h) (nTv N lam) (EE N lam) + 2 * ∑ i ∈ Finset.range (KK N lam), cSpv N lam i +
    12 * ∑ i ∈ Finset.range (KK N lam), nTv N lam i + 3 * nV (bI hX hC h) (n2v N lam + mS lam + mS lam) < _
  have e1 : (2 : ℕ) ^ 1200 = 2 ^ 1008 * 2 ^ 192 := by rw [← pow_add]
  have e2 : (2 : ℕ) ^ 1142 ≤ 2 ^ 1008 * 2 ^ 192 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e3 : (100 : ℕ) ≤ 2 ^ 192 := le_trans (by norm_num : (100 : ℕ) ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  generalize qS (bI hX hC h) (nTv N lam) (n2v N lam + mS lam + mS lam) = Qs at *
  generalize nBA (bI hX hC h) (nTv N lam) (EE N lam) = A at *
  generalize ∑ i ∈ Finset.range (KK N lam), cSpv N lam i = S at *
  generalize ∑ i ∈ Finset.range (KK N lam), nTv N lam i = T at *
  generalize nV (bI hX hC h) (n2v N lam + mS lam + mS lam) = v at *
  rw [e1] at hws
  have ha : 1 ≤ (2 : ℕ) ^ 1008 := Nat.one_le_two_pow
  have hw2 := w_ge h
  generalize (2 : ℕ) ^ 1142 = d at *
  generalize (2 : ℕ) ^ 1008 = a at *
  generalize (2 : ℕ) ^ 192 = b at *
  generalize 2 ^ w = X at *
  have hN1 : 1 ≤ N := h.hN
  have f1 : Qs ≤ a * N * w + 2 * (a * N) := by
    have : a * (N * (w + 2)) = a * N * w + 2 * (a * N) := by ring
    omega
  have f2 : S ≤ a * b * N := le_trans h2 (Nat.mul_le_mul_right _ e2)
  have f3 : 100 * (a * N * w) ≤ a * b * N * w := by
    have := Nat.mul_le_mul_left (a * N * w) e3
    have e : a * b * N * w = a * N * w * b := by ring
    rw [e]; rw [Nat.mul_comm] at this; exact this
  have f4 : N ≤ a * N := Nat.le_mul_of_pos_left _ ha
  have f5 : 2 * (a * N) ≤ a * N * w := by
    have := Nat.mul_le_mul_left (a * N) (show 2 ≤ w by omega); rw [Nat.mul_comm] at this; exact this
  have k2 : 4 * Qs + 15 * A + 2 * S + 12 * T + 3 * v ≤ a * b * (N * (w + 2)) := by
    have e : a * b * (N * (w + 2)) = a * b * N * w + 2 * (a * b * N) := by ring
    omega
  have k3 : a * b * (N * (w + 2)) = a * b * (w + 2) * N := by ring
  have k4 : a * b * (w + 2) * N ≤ X * N := Nat.mul_le_mul_right _ hws
  have k5 : X * N < X * X := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega
end inst
section hyp
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
include h
theorem w990 : 990 < 2 ^ w := lt_of_lt_of_le (by norm_num) (le_trans
  (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 10 ≤ 1200 by norm_num)) (w_big h))
theorem rhyp_all (c : ℕ) : RHyp (hJ hX hC h).toA (hJ hX hC h).toR c := by
  have hK := K_le_N h
  have hp := Nat.two_pow_pos w
  have hok := cok_all (I := bI hX hC h) (nT := nTv N lam) (n2 := n2v N lam) (m₁ := mS lam) (m₂ := mS lam) hC
    (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam))
    (lt_of_lt_of_le (by norm_num) (w990 h).le) (fA_lt hX hC h) (fB_lt hX hC h) (fC_lt h) c
  refine IPar.rhyp (hJ hX hC h) c (w990 h) (by show KK N lam < 2 ^ w; omega) (K_pos h) (NP_lt h)
    (budP_lt w N lam c) (fun j _ => cCB_lt h j) (fun j _ => cCB_lt h j) ?_ (budP_lt w N lam c)
    hok.1 hok.2.1 hok.2.2
  show 3 * EE N lam + 1 < 2 ^ w
  have h1 := E_small h; have h2 := N_gt h; have h3 := h.hNw; omega
end hyp
section cap
variable {w N lam : ℕ} (h : Hard w N lam)
include h
omit h in
theorem sp_le (i : ℕ) : 2 ^ 1140 * nTv N lam i ≤ cSpv N lam i := by unfold cSpv; omega
end cap
end Headline.HBud
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ} {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
  {N : Machine w 1021} {O : Oracle w}
theorem PFormD.ofEq_prog {P Q : Regs w 1021 → Prop} {S S' : PhS N O P Q} {mi mo : Md} {n : ℕ}
    (e : S = S') (h : PFormD bP SpP sbP MP fP NP hNP S' mi mo n) :
    (PFormD.ofEq e h).V = h.V ∧ HEq (PFormD.ofEq e h).ν h.ν ∧ HEq (PFormD.ofEq e h).prog h.prog :=
  ⟨rfl, HEq.rfl, HEq.rfl⟩
theorem PFormD.dite_neg {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo n)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo n) (h : ¬c) :
    @PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo n d1 d2 =
      PFormD.ofEq (dif_neg h) (d2 h) := dif_neg h
end Headline.PForm
end
section
set_option autoImplicit false
namespace Headline.WOram
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.Lazy Headline.WSys
section tape
theorem map_const' {α β : Type} (p : PMF α) (b : β) : p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const _ _
end tape
end Headline.WOram
end
section
set_option autoImplicit false
namespace Headline.WSim
open OblivRAM Headline.WOram Headline.WIdeal Headline.PRun Headline.PForm Headline.PProc
section couple
open Classical
variable {α Z : Type}
noncomputable def cond (p : PMF α) (F : α → Z) (z : Z) : PMF α :=
  if hz : ∃ a ∈ F ⁻¹' {z}, a ∈ p.support then p.filter _ hz else p
theorem map_apply_ind (p : PMF α) (F : α → Z) (a : α) :
    (p.map F) (F a) = ∑' a', (F ⁻¹' {F a}).indicator p a' := by
  rw [PMF.map_apply]
  congr 1; funext a'
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, eq_comm]
theorem marg (p : PMF α) (F : α → Z) : (p.map F).bind (cond p F) = p := by
  ext a
  rw [PMF.bind_apply, tsum_eq_single (F a)]
  · by_cases ha : a ∈ p.support
    · have hz : ∃ a' ∈ F ⁻¹' {F a}, a' ∈ p.support := ⟨a, rfl, ha⟩
      rw [cond, dif_pos hz, PMF.filter_apply, map_apply_ind,
        Set.indicator_of_mem (show a ∈ F ⁻¹' {F a} from rfl)]
      have h0 : (∑' a', (F ⁻¹' {F a}).indicator p a') ≠ 0 := by
        intro h0
        have := ENNReal.tsum_eq_zero.1 h0 a
        rw [Set.indicator_of_mem (show a ∈ F ⁻¹' {F a} from rfl)] at this
        exact ha this
      have h1 : (∑' a', (F ⁻¹' {F a}).indicator p a') ≠ ⊤ := p.tsum_coe_indicator_ne_top _
      rw [mul_comm (p a), ← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
    · have hpa : p a = 0 := (PMF.apply_eq_zero_iff p a).2 ha
      rw [hpa]
      unfold cond
      split_ifs with hz
      · rw [PMF.filter_apply_eq_zero_iff _ _ |>.2 (Or.inr ha), mul_zero]
      · rw [hpa, mul_zero]
  · intro z hz
    unfold cond
    split_ifs with h
    · rw [PMF.filter_apply_eq_zero_of_notMem _ (show a ∉ F ⁻¹' {z} from fun h' => hz h'.symm), mul_zero]
    · have : (p.map F) z = 0 := by
        rw [PMF.apply_eq_zero_iff, PMF.support_map]
        rintro ⟨a', ha', rfl⟩
        exact h ⟨a', rfl, ha'⟩
      rw [this, zero_mul]
theorem cond_supp (p : PMF α) (F : α → Z) (z : Z) (hz : z ∈ (p.map F).support) :
    ∀ a ∈ (cond p F z).support, F a = z := by
  intro a ha
  rw [PMF.support_map] at hz
  obtain ⟨a', ha', rfl⟩ := hz
  have hz' : ∃ a ∈ F ⁻¹' {F a'}, a ∈ p.support := ⟨a', rfl, ha'⟩
  rw [cond, dif_pos hz', PMF.mem_support_filter_iff] at ha
  exact ha.1
theorem coupling_of_map_eq {U V : Type} (μ : PMF U) (ν : PMF V) (f : U → Z) (g : V → Z)
    (h : μ.map f = ν.map g) :
    ∃ κ : PMF (U × V), κ.map Prod.fst = μ ∧ κ.map Prod.snd = ν ∧ ∀ q ∈ κ.support, f q.1 = g q.2 := by
  refine ⟨(μ.map f).bind fun z => (cond μ f z).bind fun u => (cond ν g z).map (Prod.mk u), ?_, ?_, ?_⟩
  · rw [PMF.map_bind]
    conv_rhs => rw [← marg μ f]
    congr 1; funext z
    rw [PMF.map_bind]
    conv_rhs => rw [← PMF.bind_pure (cond μ f z)]
    congr 1; funext u
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  · rw [PMF.map_bind]
    conv_rhs => rw [← marg ν g, ← h]
    congr 1; funext z
    rw [PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    rw [show PMF.map (fun x => x) (cond ν g z) = cond ν g z from PMF.map_id _]
    exact PMF.bind_const _ _
  · intro q hq
    rw [PMF.mem_support_bind_iff] at hq
    obtain ⟨z, hz, hq⟩ := hq
    rw [PMF.mem_support_bind_iff] at hq
    obtain ⟨u, hu, hq⟩ := hq
    rw [PMF.support_map] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    have hz' : z ∈ (ν.map g).support := h ▸ hz
    exact (cond_supp μ f z hz u hu).trans (cond_supp ν g z hz' v hv).symm
end couple
end Headline.WSim
end
section
set_option autoImplicit false
namespace Headline.WIdealD
open OblivRAM Headline.Dict Headline.PExec Headline.PProc Headline.PForm Headline.WIdeal Headline.DOpP Headline.Regmap Headline.DOp Headline.GCall Headline.PCorr CombX.Call
variable {w : ℕ}
section gen
variable {σ : Type} (NP : ℕ) (hNP : 0 < NP)
theorem ievl_append_full (q : List (PIns σ w)) : ∀ (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w)
    (S : ℕ → Trace) (i : ℕ),
    ievl NP hNP (p ++ q) s D S i =
      ((ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).1,
       (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).2.1,
       (ievl NP hNP p s D S i).2.2.1 ++
         (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).2.2.1,
       (ievl NP hNP p s D S i).2.2.2 ++
         (ievl NP hNP q (ievl NP hNP p s D S i).1 (ievl NP hNP p s D S i).2.1 S (i + cntQ p)).2.2.2) := by
  intro p
  induction p with
  | nil => intro s D S i; simp [ievl, cntQ]
  | cons ins p ih =>
    intro s D S i
    cases ins with
    | up u => simp only [List.cons_append, ievl, cntQ]; exact ih _ D S i
    | acc a u =>
      simp only [List.cons_append, ievl, cntQ]
      rw [ih, show i + (cntQ p + 1) = i + 1 + cntQ p by omega]
theorem ievl_up (u : σ → σ) (p : List (PIns σ w)) (s : σ) (D : Fin NP → Word w) (S : ℕ → Trace) (i : ℕ) :
    ievl NP hNP (PIns.up u :: p) s D S i = ievl NP hNP p (u s) D S i := rfl
theorem ievl_nil (s : σ) (D : Fin NP → Word w) (S : ℕ → Trace) (i : ℕ) :
    ievl NP hNP ([] : List (PIns σ w)) s D S i = (s, D, [], []) := rfl
end gen
section dprog
variable (NP : ℕ) (hNP : 0 < NP)
theorem toReq_addr' (q : LReq w) (hq : q.2.1 < NP) : (toReq NP hNP q).addr = ⟨q.2.1, hq⟩ := by
  apply Fin.ext
  show q.2.1 % NP = q.2.1
  exact Nat.mod_eq_of_lt hq
theorem ievl_liftD (S : ℕ → Trace) : ∀ (p : List (LIns (DS w) w)) (a : Option (Regs w 1021 × Mem w × Trace))
    (s : DS w) (b : Hist w) (D : Fin NP → Word w) (m : Mem w) (i : ℕ),
    (∀ j : Fin NP, D j = m j) → AddrRun NP p s m →
    (ievl NP hNP (p.map liftD) (a, s, b) D S i).1 = (a, (lexec p s m).1, b ++ seg S p s m i) ∧
    (∀ j : Fin NP, (ievl NP hNP (p.map liftD) (a, s, b) D S i).2.1 j = (lexec p s m).2.1 j) ∧
    (ievl NP hNP (p.map liftD) (a, s, b) D S i).2.2.1 = seg S p s m i ∧
    (ievl NP hNP (p.map liftD) (a, s, b) D S i).2.2.2 = (lexec p s m).2.2 := by
  intro p
  induction p with
  | nil => intro a s b D m i hD _; exact ⟨by simp [ievl, lexec, seg], hD, rfl, rfl⟩
  | cons ins p ih =>
    intro a s b D m i hD hA
    cases ins with
    | up u =>
      have hA' : AddrRun NP p (u s) m := fun q hq => hA q (by simpa [lexec] using hq)
      exact ih a (u s) b D m i hD hA'
    | rd ad u =>
      have h0 : ad s < NP := hA (false, ad s, Word.zero w) (by simp [lexec])
      have hA' : AddrRun NP p (u s (m (ad s))) m := fun q hq => hA q (by simp [lexec, hq])
      have hv : D (toReq NP hNP (false, ad s, Word.zero w)).addr = m (ad s) := by
        rw [toReq_addr' NP hNP _ h0]; exact hD _
      have hiD : iD NP (toReq NP hNP (false, ad s, Word.zero w)) D = D := rfl
      have e := ih a (u s (m (ad s))) (b ++ [(m (ad s), S i)]) D m (i + 1) hD hA'
      simp only [List.map_cons, liftD, ievl, hv, hiD]
      refine ⟨?_, e.2.1, ?_, ?_⟩
      · rw [e.1]; simp [lexec, seg]
      · rw [e.2.2.1]; rfl
      · rw [e.2.2.2]; rfl
    | wr ad v u =>
      have h0 : ad s < NP := hA (true, ad s, v s) (by simp [lexec])
      have hA' : AddrRun NP p (u s) (Function.update m (ad s) (v s)) := fun q hq =>
        hA q (by simp [lexec, hq])
      have hv : D (toReq NP hNP (true, ad s, v s)).addr = m (ad s) := by
        rw [toReq_addr' NP hNP _ h0]; exact hD _
      have hD' : ∀ j : Fin NP, iD NP (toReq NP hNP (true, ad s, v s)) D j =
          Function.update m (ad s) (v s) j := by
        intro j
        have e1 : iD NP (toReq NP hNP (true, ad s, v s)) D = Function.update D ⟨ad s, h0⟩ (v s) := by
          unfold iD; rw [toReq_addr' NP hNP (true, ad s, v s) h0]; rfl
        rw [e1]
        by_cases hj : (j : ℕ) = ad s
        · have : j = ⟨ad s, h0⟩ := Fin.ext hj
          subst this; simp
        · rw [Function.update_of_ne (fun h => hj (by rw [h])), Function.update_of_ne hj]
          exact hD j
      have e := ih a (u s) (b ++ [(m (ad s), S i)]) (iD NP (toReq NP hNP (true, ad s, v s)) D)
        (Function.update m (ad s) (v s)) (i + 1) hD' hA'
      simp only [List.map_cons, liftD, ievl, hv]
      refine ⟨?_, e.2.1, ?_, ?_⟩
      · rw [e.1]; simp [lexec, seg]
      · rw [e.2.2.1]; rfl
      · rw [e.2.2.2]; rfl
variable (bP SpP : ℕ)
theorem ievl_dopProg (S : ℕ → Trace) (p : List (LIns (DS w) w)) (C : ℕ) (x : CS w) (D : Fin NP → Word w)
    (m : Mem w) (i : ℕ) (hD : ∀ j : Fin NP, D j = m j) (hA : AddrRun NP p (startU x).2.1 m) :
    (ievl NP hNP (dopProg bP SpP p C) x D S i).1 =
      finD bP SpP p C (x.1, (lexec p (startU x).2.1 m).1, seg S p (startU x).2.1 m i) ∧
    (∀ j : Fin NP, (ievl NP hNP (dopProg bP SpP p C) x D S i).2.1 j = (lexec p (startU x).2.1 m).2.1 j) ∧
    (ievl NP hNP (dopProg bP SpP p C) x D S i).2.2.1 = seg S p (startU x).2.1 m i ∧
    (ievl NP hNP (dopProg bP SpP p C) x D S i).2.2.2 = (lexec p (startU x).2.1 m).2.2 := by
  have e := ievl_liftD NP hNP S p (startU x).1 (startU x).2.1 [] D m i hD hA
  simp only [dopProg, ievl_up]
  rw [ievl_append_full]
  have hs : startU x = ((startU x).1, (startU x).2.1, []) := rfl
  rw [hs, e.1]
  simp only [ievl, List.nil_append, List.append_nil]
  exact ⟨rfl, e.2.1, e.2.2.1, e.2.2.2⟩
theorem finD_ok (p : List (LIns (DS w) w)) (C : ℕ) (rh : Regs w 1021) (mh : Mem w) (t : Trace)
    (s : DS w) (hs : Hist w) (hg : gok SpP C (gcnt rh) hs = true) :
    finD bP SpP p C (some (rh, mh, t), s, hs) = (some (dctl p rh hs, mh, t ++ relT bP (trs hs)), s, hs) := by
  simp only [finD, if_pos hg]
theorem getDS_dctl_seg (hw : 1 ≤ w) (S : ℕ → Trace) (p : List (LIns (DS w) w)) (rh : Regs w 1021)
    (m : Mem w) (i : ℕ) (hB : AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) p (getDS rh)) :
    getDS (dctl p rh (seg S p (getDS rh) m i)) = (lexec p (getDS rh) m).1 := by
  rw [Flat.getDS_dctl hw p rh _ hB]
  have := aexec_seg S p (getDS rh) m i []
  rw [List.append_nil] at this
  rw [this]
end dprog
end Headline.WIdealD
end
section
set_option autoImplicit false
namespace Headline.WSeg
open OblivRAM Headline.WOram Headline.WIdeal Headline.WSim Headline.PRun Headline.PForm Headline.PProc Headline.WIdealD
variable {w K m₁ m₂ : ℕ}
section cfg
variable (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
theorem cstep_append (p q : List (PIns (MS w) w)) (x : CSt w NP) :
    cstep NP hNP S (p ++ q) x = cstep NP hNP S q (cstep NP hNP S p x) := by
  simp only [cstep]
  rw [ievl_append_full, cntQ_append, Nat.add_assoc]
end cfg
end Headline.WSeg
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
section circ0
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
theorem cBs_law0 (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∃ σc : (Fin (Sz ns) → Bool) → Perm (Fin (Sz ns)),
      ∀ (mem : Mem w) (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3),
        Exch.nR mkR (cat ns (fun i r => nrm (y i r))) ≤ nT →
        ((PMF.uniformOfFintype ((i : Fin (k + 1)) → Perm (Fin (ns i)))).bind fun σs =>
          PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT)
            (wB ns bs mem (fun i => y i ∘ (Function.update σs 0 (1 : Perm (Fin (ns 0)))) i))) =
        (PMF.uniformOfFintype (Perm (Fin nT))).map (fun π : Perm (Fin nT) =>
          PerfORAM.writeRecs (clean ns bs rz W Q tb tSp nT mem) tb
            (Exch.cmpT mkR zR σc (cat ns (fun i r => nrm (y i r))) ∘ π)) := by
  obtain ⟨σ, hT, hrest⟩ := rest_law hM hC hR h
  refine ⟨σ, fun mem y hRn => ?_⟩
  have hw := h.hw
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) h.hS
  obtain ⟨cO, hcO, -, -, hcostO, hlawO⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, -, -, -, hlawM⟩ := mul0_spec (w := w) hM ns h.hS
  obtain ⟨cR, hcR, -, -, -, hlawR⟩ := rd0_spec (w := w) hR nT h.hnT
  rw [hcM, hcR] at hrest
  set x₀ := cat ns (fun i r => nrm (y i r)) with hx₀
  set F : (Fin nT → Rec w 3) → Mem w := PerfORAM.writeRecs (clean ns bs rz W Q tb tSp nT mem) tb with hF
  set R : (Fin (Sz ns) → Rec w 3) → PMF (Fin nT → Rec w 3) := fun x =>
    (PMF.uniformOfFintype cM.Tape).bind fun tm => (PMF.uniformOfFintype cR.Tape).map fun tr =>
      OptShuffle.output cR tr (Exch.cmpT (T := nT) mkR zR σ (nrmA (OptShuffle.output cM tm x))) with hR'
  have hBo : Bo ns ≤ Bq ns nT := (B_le h).1
  have hO0 : bs 0 + 3 * ns 0 ≤ Q ∨ Q + Bo ns ≤ bs 0 := by
    have := h.hrz 0; rcases h.hBQ 0 with h1 | h1 <;> [left; right] <;> omega
  have hD : BDisj ns bs := fun i j hij => by
    have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
  have hstep : ∀ σs : (i : Fin (k + 1)) → Perm (Fin (ns i)),
      PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) (wB ns bs mem (fun i => y i ∘ σs i)) =
        (PMF.uniformOfFintype (Perm (Fin (ns 0)))).bind fun π =>
          (R (x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 π))).map F := by
    intro σs
    unfold cBs
    rw [hcO, RunD_plcA cO _ 3 (ns 0) (Bo ns) (bs 0) Q (by norm_num) hcostO hO0]
    have hrd : readRecs w 3 (ns 0) (bs 0) (wB ns bs mem (fun i => y i ∘ σs i)) = y 0 ∘ σs 0 := by
      funext r c; exact wB_in ns bs mem _ hD 0 r c
    rw [hrd]
    rw [show (fun u => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
        (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem (fun i => y i ∘ σs i))) (bs 0)
          (OptShuffle.output cO u (y 0 ∘ σs 0)))) =
        (fun v => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
          (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem (fun i => y i ∘ σs i))) (bs 0) v)) ∘
          (fun u => OptShuffle.output cO u (y 0 ∘ σs 0)) from rfl, ← PMF.bind_map, hlawO, PMF.bind_map]
    have key : ∀ π : Perm (Fin (ns 0)), PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
        (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem (fun i => y i ∘ σs i))) (bs 0) ((y 0 ∘ σs 0) ∘ π)) =
        (R (x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 (σs 0 * π)))).map F := by
      intro π
      rw [wB_upd h, upd_comp, hrest, clean_wB h, gath_wB h]
      rw [show (cat ns fun i r => nrm ((y i ∘ Function.update σs 0 (σs 0 * π) i) r)) =
        x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 (σs 0 * π)) from
          cat_comp ns (fun i r => nrm (y i r)) _]
      rw [hR', PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun tm => ?_)
      rw [PMF.map_comp]; rfl
    exact (congrArg (PMF.bind _) (funext fun π => key π)).trans
      (mulL_avg (σs 0) (fun π => (R (x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 π))).map F))
  simp_rw [hstep]
  simp only [Function.update_idem]
  rw [upd_avg (fun σs => (R (x₀ ∘ OptShuffle.multiBlockPerm ns σs)).map F)]
  have hnx : nrmA x₀ = x₀ := by funext j; simp only [nrmA, hx₀, cat]; exact nrm_nrm hw _
  have hd : ∀ i, mkR (x₀ i) = false → x₀ i = zR := by
    intro i hi; simp only [hx₀, cat] at hi ⊢; exact nrm_dummy hw _ hi
  have hM' : (PMF.uniformOfFintype (((i : Fin (k + 1)) → Perm (Fin (ns i))) × cM.Tape)).map
      (fun ω => nrmA (OptShuffle.output cM ω.2 (x₀ ∘ OptShuffle.multiBlockPerm ns ω.1))) =
      (PMF.uniformOfFintype (Perm (Fin (∑ i, ns i)))).map (fun π : Perm (Fin (∑ i, ns i)) => x₀ ∘ π) := by
    have := congrArg (PMF.map nrmA) (hlawM x₀)
    rw [PMF.map_comp, PMF.map_comp] at this
    rw [show (fun ω : ((i : Fin (k + 1)) → Perm (Fin (ns i))) × cM.Tape =>
      nrmA (OptShuffle.output cM ω.2 (x₀ ∘ OptShuffle.multiBlockPerm ns ω.1))) =
      nrmA ∘ (fun ω => OptShuffle.output cM ω.2 (x₀ ∘ OptShuffle.multiBlockPerm ns ω.1)) from rfl, this]
    congr 1; funext π
    show nrmA (x₀ ∘ π) = x₀ ∘ π
    rw [nrmA_comp, hnx]
  have hu0 : ∀ i, mkR (Exch.cmpT (T := nT) mkR zR σ x₀ i) = false → Exch.cmpT (T := nT) mkR zR σ x₀ i = zR := by
    intro i hi
    unfold Exch.cmpT at hi ⊢
    split_ifs at hi ⊢ with h1
    · exact hd _ hi
    · rfl
  have hch := Shuf.chain mkR zR ns σ (fun tm x => nrmA (OptShuffle.output cM tm x))
    (fun tr u => OptShuffle.output cR tr u) x₀ hT (mkR_zR hw) hd hRn hM' (hlawR _ hu0)
  rw [show ((PMF.uniformOfFintype ((i : Fin (k + 1)) → Perm (Fin (ns i)))).bind fun σs =>
      (R (x₀ ∘ OptShuffle.multiBlockPerm ns σs)).map F) =
    (((PMF.uniformOfFintype ((i : Fin (k + 1)) → Perm (Fin (ns i)))).bind fun σs =>
      (PMF.uniformOfFintype cM.Tape).bind fun tm => (PMF.uniformOfFintype cR.Tape).map fun tr =>
        OptShuffle.output cR tr (Exch.cmpT (T := nT) mkR zR σ (nrmA (OptShuffle.output cM tm
          (x₀ ∘ OptShuffle.multiBlockPerm ns σs)))))).map F by rw [PMF.map_bind], hch, PMF.map_comp]
  rfl
end circ0
end Headline.CircBS
end
section
set_option autoImplicit false
namespace Headline.WMerge
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB Headline.CircBS OblivCircuit OptCompactLib Equiv
open Headline.WOram
variable {w : ℕ}
theorem rdT_write (tb nT : ℕ) (mem : Mem w) (z : Fin nT → Rec w 3) :
    rdT tb nT (PerfORAM.writeRecs mem tb z) = fun j => decElem (z j) := by
  funext j; simp only [rdT, PerfORAM.readRecs_writeRecs]
theorem okR_comp {m n0 : ℕ} {ns : Fin m → ℕ} (nT : ℕ) (y : (i : Fin (m + 1)) → Fin (nsB n0 ns i) → Rec w 3)
    (σs : (i : Fin (m + 1)) → Perm (Fin (nsB n0 ns i))) :
    okR nT (fun i => y i ∘ ⇑(σs i)) ↔ okR nT y := by
  unfold okR
  have e : cat (nsB n0 ns) (fun i r => nrm ((y i ∘ ⇑(σs i)) r)) =
      cat (nsB n0 ns) (fun i r => nrm (y i r)) ∘ OptShuffle.multiBlockPerm (nsB n0 ns) σs :=
    cat_comp (nsB n0 ns) (fun i r => nrm (y i r)) σs
  rw [e]
  unfold Exch.nR
  rw [Exch.count_perm]
section merge
variable (hA : RInst.AccC) {m n0 nT : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 nT ns)
noncomputable def σc : (Fin (Sz (nsB n0 ns)) → Bool) → Perm (Fin (Sz (nsB n0 ns))) :=
  Classical.choose (cBs_law0 hA.orp hA.multi hA.cmp hA.rd L.hL)
end merge
end Headline.WMerge
end
section
set_option autoImplicit false
namespace Headline.HCap
open Headline.HSched Headline.HInst
theorem two_adic (r : ℕ) : ∃ q, r + 1 = 2 ^ padicValNat 2 (r + 1) * (2 * q + 1) := by
  have hd : 2 ^ padicValNat 2 (r + 1) ∣ r + 1 := pow_padicValNat_dvd
  have hnd : ¬ 2 ^ (padicValNat 2 (r + 1) + 1) ∣ r + 1 := pow_succ_padicValNat_not_dvd (by omega)
  generalize padicValNat 2 (r + 1) = v at *
  obtain ⟨m, hm⟩ := hd
  have hodd : m % 2 = 1 := by
    by_contra hc
    apply hnd
    obtain ⟨k, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨k, by rw [hm, pow_succ]; ring⟩
  exact ⟨m / 2, by rw [hm]; congr 1; omega⟩
theorem bit_succ (r t q i : ℕ) (h : r + 1 = 2 ^ t * (2 * q + 1)) :
    ((r + 1) / 2 ^ i % 2 = 1 ↔ (i = t ∨ (t < i ∧ r / 2 ^ i % 2 = 1))) := by
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  rcases lt_trichotomy i t with hi | hi | hi
  ·
    have hdv : 2 ^ (i + 1) ∣ r + 1 := by
      rw [h]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    obtain ⟨k, hk⟩ := hdv
    have : (r + 1) / 2 ^ i = 2 * k := by
      rw [hk, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
    rw [this]; constructor
    · intro h'; omega
    · rintro (h' | ⟨h', _⟩) <;> omega
  · subst hi
    have : (r + 1) / 2 ^ i = 2 * q + 1 := by rw [h, Nat.mul_div_cancel_left _ hp]
    rw [this]; simp
  ·
    obtain ⟨d, rfl⟩ : ∃ d, i = t + 1 + d := ⟨i - t - 1, by omega⟩
    have e1 : r + 1 = 2 ^ (t + 1) * q + 2 ^ t := by rw [h, pow_succ]; ring
    have e2 : r = 2 ^ (t + 1) * q + (2 ^ t - 1) := by omega
    have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have d1 : (r + 1) / 2 ^ (t + 1) = q := by
      rw [e1, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.add_zero]
    have d2 : r / 2 ^ (t + 1) = q := by
      rw [e2, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have e3 : ∀ x, x / 2 ^ (t + 1 + d) = x / 2 ^ (t + 1) / 2 ^ d := fun x => by
      rw [pow_add, Nat.div_div_eq_div_mul]
    rw [e3, e3, d1, d2]
    constructor
    · intro h'; exact Or.inr ⟨by omega, h'⟩
    · rintro (h' | ⟨_, h'⟩)
      · omega
      · exact h'
theorem fullR_iff (K : ℕ) : ∀ (r i : ℕ), i + 1 < K → (fullR K r i = true ↔ r / 2 ^ i % 2 = 1)
  | 0, i, _ => by simp [fullR]
  | r + 1, i, hi => by
    obtain ⟨q, hq⟩ := two_adic r
    have ih := fullR_iff K r i hi
    have hb := bit_succ r _ q i hq
    by_cases hK : padicValNat 2 (r + 1) ≤ K - 1
    · have htg : tgt K (r + 1) = padicValNat 2 (r + 1) := by unfold tgt; rw [min_eq_left hK]
      simp only [fullR, htg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hb, ih]
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inr h1
        · exact Or.inl ⟨h2, h1⟩
    · have htg : tgt K (r + 1) = K - 1 := by unfold tgt; rw [min_eq_right (by omega)]
      simp only [fullR, htg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [hb, ih]
      constructor
      · rintro (⟨_, h2⟩ | h1) <;> omega
      · rintro (h1 | ⟨h1, _⟩) <;> omega
theorem srcs_of_tgt (K r : ℕ) (hr : 0 < r) (ht : tgt K r + 1 < K) :
    (∀ i < tgt K r, fullR K (r - 1) i = true) ∧ fullR K (r - 1) (tgt K r) = false := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨q, hq⟩ := two_adic r'
  have htv : tgt K (r' + 1) = padicValNat 2 (r' + 1) := by
    unfold tgt; rw [min_eq_left]; unfold tgt at ht
    by_contra hc; rw [min_eq_right (by omega)] at ht; omega
  rw [htv] at ht ⊢
  set t := padicValNat 2 (r' + 1)
  clear_value t
  have e2 : r' = 2 ^ (t + 1) * q + (2 ^ t - 1) := by
    have h1 : 2 ^ (t + 1) * q + 2 ^ t = r' + 1 := by rw [hq, pow_succ]; ring
    have hp := Nat.two_pow_pos t
    omega
  refine ⟨fun i hi => (fullR_iff K r' i (by omega)).2 ?_, ?_⟩
  ·
    have hlt : 2 ^ i < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) hi
    obtain ⟨d, rfl⟩ : ∃ d, t = i + 1 + d := ⟨t - i - 1, by omega⟩
    have e : 2 ^ (i + 1 + d) - 1 = 2 ^ i * (2 * 2 ^ d - 1) + (2 ^ i - 1) := by
      have h1 : 2 ^ (i + 1 + d) = 2 ^ i * (2 * 2 ^ d) := by rw [pow_add, pow_add, pow_one]; ring
      have h2 : 1 ≤ 2 * 2 ^ d := by have := Nat.two_pow_pos d; omega
      have h3 := Nat.two_pow_pos i
      rw [h1, Nat.mul_sub, Nat.mul_one]
      have : 2 ^ i ≤ 2 ^ i * (2 * 2 ^ d) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have e3 : 2 ^ (i + 1 + d + 1) * q = 2 ^ i * (2 * 2 ^ (d + 1) * q) := by
      rw [show i + 1 + d + 1 = i + (d + 1 + 1) by ring, pow_add, pow_succ]; ring
    rw [e2, e, e3, ← Nat.add_assoc, ← Nat.mul_add, Nat.mul_add_div (Nat.two_pow_pos i),
      Nat.div_eq_of_lt (by have := Nat.two_pow_pos i; omega), Nat.add_zero]
    have : 2 * 2 ^ d - 1 = 2 * (2 ^ d - 1) + 1 := by have := Nat.two_pow_pos d; omega
    rw [this, Nat.mul_assoc]
    generalize 2 ^ (d + 1) * q = A
    generalize 2 ^ d - 1 = B
    omega
  ·
    rcases hb : fullR K r' t with _ | _
    · rfl
    · exfalso
      have h1 := (fullR_iff K r' t (by omega)).1 hb
      have hlt : 2 ^ t - 1 < 2 ^ t := by have := Nat.two_pow_pos t; omega
      have e3 : 2 ^ (t + 1) * q = 2 ^ t * (2 * q) := by rw [pow_succ]; ring
      rw [e2, e3, Nat.mul_add_div (Nat.two_pow_pos t), Nat.div_eq_of_lt hlt, Nat.add_zero] at h1
      omega
end Headline.HCap
end
section
set_option autoImplicit false
namespace Headline.WOL
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.WOram Headline.WInst Headline.WSched Headline.Access Headline.DView CombX.Call Headline.CCall Headline.HSched Headline.HInst Headline.RInst Headline.HBud
variable {w : ℕ}
theorem dedup_nodup_keys : ∀ l : List (Ent w), ((dedup l).map key).Nodup
  | [] => List.nodup_nil
  | e :: l => by
    rw [dedup, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, (dedup_nodup_keys l).sublist (List.filter_sublist.map _)⟩
    obtain ⟨e', he', hk⟩ := List.mem_map.1 hm
    have := (List.mem_filter.1 he').2
    simp [hk] at this
end Headline.WOL
end
section
set_option autoImplicit false
namespace Headline.WPre
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall Headline.Access Headline.PRun Headline.WIdeal Headline.WIdealD Headline.PCorr
variable {w : ℕ}
section lift
variable (NP : ℕ) (hNP : 0 < NP)
theorem ievl_liftH (S : ℕ → Trace) : ∀ (p : List (PIns (CS w) w)) (h : Hist w) (s : CS w)
    (D : Fin NP → Word w) (i : ℕ),
    ievl NP hNP (p.map liftH) (h, s) D S i =
      ((h, (ievl NP hNP p s D S i).1), (ievl NP hNP p s D S i).2.1, (ievl NP hNP p s D S i).2.2.1,
        (ievl NP hNP p s D S i).2.2.2) := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons ins p ih =>
    intro h s D i
    cases ins with
    | up u => exact ih h (u s) D i
    | acc q u =>
      simp only [List.map_cons, liftH, ievl]
      rw [ih]
theorem detU_some (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (rh : Regs w 1021) (mh : Mem w)
    (t : Trace) (s : DS w) (b : Hist w) :
    detU d (some (rh, mh, t), s, b) = (some ((d rh mh).1, (d rh mh).2.1, t ++ (d rh mh).2.2), s, b) := rfl
end lift
end Headline.WPre
end
section
set_option autoImplicit false
namespace Headline.WRel
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched
section guard
open Headline.DOpP Headline.GCall Headline.DOp Headline.Dict Headline.PExec Headline.Regmap
variable {w : ℕ}
theorem gokT_mono (Sp C : ℕ) : ∀ (ts : List Trace) (g g' : ℕ), g ≤ g' → gokT Sp C g' ts = true →
    gokT Sp C g ts = true
  | [], _, _, _, _ => rfl
  | t :: ts, g, g', hg, h => by
    simp only [gokT, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1, by omega⟩, gokT_mono Sp C ts _ _ (by omega) h.2⟩
theorem gcnt_dstepR_le (r : Regs w 1021) (s : DS w) (g k : ℕ) : gcnt (dstepR r s g k) ≤ g := by
  by_cases hg : g < 2 ^ w * 2 ^ w
  · rw [gcnt_dstepR _ _ _ _ hg]
  · exact le_trans (gcnt_lt _).le (by omega)
theorem gcnt_dctl_le : ∀ (q : List (LIns (DS w) w)) (r : Regs w 1021) (hs : Hist w),
    gcnt (dctl q r hs) ≤ gcnt r + (hs.map fun x => x.2.length).sum := by
  intro q
  induction q with
  | nil => intro r hs; simp [dctl]
  | cons ins q ih =>
    intro r hs
    cases ins with
    | up u =>
      simp only [dctl]
      refine le_trans (ih _ hs) ?_
      rw [gcnt_setPc, gcnt_setDS]
    | rd ad u =>
      simp only [dctl]
      refine le_trans (ih _ _) ?_
      have h1 := gcnt_dstepR_le r (u (getDS r) (hs.headD (Word.zero w, [])).1)
        (gcnt r + (hs.headD (Word.zero w, [])).2.length) (pcOf r + 1)
      cases hs with
      | nil => simp at h1 ⊢; omega
      | cons x hs => simp at h1 ⊢; omega
    | wr ad v u =>
      simp only [dctl]
      refine le_trans (ih _ _) ?_
      have h1 := gcnt_dstepR_le r (u (getDS r)) (gcnt r + (hs.headD (Word.zero w, [])).2.length) (pcOf r + 1)
      cases hs with
      | nil => simp at h1 ⊢; omega
      | cons x hs => simp at h1 ⊢; omega
end guard
section rel
open Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec
variable {w m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (P : WPar w 990 m₁ m₂)
  (ρ : P.R → WOL.WR w) (O : Oracle w)
section obB
open Headline.Rebuild Headline.WPre Headline.WIdealD Headline.WSeg Headline.XLoop Headline.PProc Headline.PCorr Headline.Seg
theorem dite_neg_parts {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
    {N : Machine w 1021} {O : Oracle w} {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {k : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo k)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo k) (h : ¬c) :
    (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).V = (d2 h).V ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).ν (d2 h).ν ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).prog (d2 h).prog := by
  rw [PFormD.dite_neg _ _ h]; exact PFormD.ofEq_prog _ _
theorem dite_neg_goal {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
    {N : Machine w 1021} {O : Oracle w} {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {k : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo k)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo k) (h : ¬c) {V' : Type} {ν' : PMF V'}
    {prog' : V' → List (PIns (CS w) w)}
    (hV : (d2 h).V = V') (hν : HEq (d2 h).ν ν') (hp : HEq (d2 h).prog prog') :
    (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).V = V' ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).ν ν' ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).prog prog' := by
  obtain ⟨e1, e2, e3⟩ := dite_neg_parts (dec := dec) d1 d2 h
  exact ⟨e1.trans hV, e2.trans hν, e3.trans hp⟩
end obB
end rel
end Headline.WRel
end
section
set_option autoImplicit false
namespace Headline.WRelF
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
theorem inst_layL (I : Inst.IPar w) : LayL I.toA := by
  refine ⟨fun j => le_refl (I.cOff j + 990), fun i j hij y h1 h2 => ?_⟩
  have := I.lev_disj hij y ⟨h1, by show y < I.cOff i + 990 + I.cSp i; exact h2⟩
  show y < I.cOff j ∨ I.cOff j + 990 + I.cSp j ≤ y
  exact this
theorem inst_layL' (I : Inst.IPar w) (p : RPar w) : LayL (Rebuild.withR I.toA p) := inst_layL I
section tape
variable {K : ℕ}
theorem detRun_tc (O : Oracle w) {M M' : Machine w K} {f f' : ℕ} (hM : M = M') (hf : f = f')
    (u : Fin f → Tape.Coin M) : Tape.detRun M O f u = Tape.detRun M' O f' (tc hM hf u) := by
  subst hM; subst hf; rfl
end tape
section regs
theorem rd_setPh' (r : Regs w 1021) (k : ℕ) : rd hC9 (setPh r k) = rd hC9 r := by
  funext i
  simp only [rd, setPh]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; have := i.isLt; simp [phR, cR] at *; omega
theorem rd_setIn' (r : Regs w 1021) (x : Fin 3 → Word w) : rd hC9 (setIn r x) = setIn (rd hC9 r) x := by
  funext i
  simp only [rd, setIn, Fin.val_castLE]
end regs
end Headline.WRelF
end
section
set_option autoImplicit false
namespace Headline.WRelI
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section small
variable {w : ℕ}
theorem htcost_sp {n m₁ m₂ K : ℕ} {M : Machine w K} {f : ℕ} {Cb Cl Ce : ℝ} {S S' : ℕ}
    (h : OblivHT2.HTCostX n m₁ m₂ M f Cb Cl Ce S) (hS : S ≤ S') :
    OblivHT2.HTCostX n m₁ m₂ M f Cb Cl Ce S' := fun O a T π x hx => by
  obtain ⟨h1, h2, h3, h4⟩ := h O a T π x hx
  exact ⟨h1, h2, h3, fun e he => lt_of_lt_of_le (h4 e he) hS⟩
end small
end Headline.WRelI
end
section
set_option autoImplicit false
namespace Headline.WIMrg
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB Headline.CircBS OblivCircuit Equiv Headline.WMerge Headline.WOram
variable {w : ℕ}
section blk0
open Headline.WOL
def d1S (l : List (Ent w)) : List (Elem w) :=
  (l.mergeSort fun e e' => decide (key e ≤ key e')).map toElem
theorem d1S_perm (l : List (Ent w)) : (d1S l).Perm (l.map toElem) :=
  (List.mergeSort_perm _ _).map _
theorem d1A_eq (n : ℕ) (l : List (Ent w)) : d1A n l = fun i : Fin n => (d1S l).getD i none := rfl
theorem d1A_mem (n : ℕ) (l : List (Ent w)) (hn : l.length ≤ n) (k v : OblivRAM.Word w) :
    (∃ i, d1A n l i = some (k, v)) ↔ ∃ e ∈ l, e 0 = k ∧ e 2 = v := by
  have hlen : (d1S l).length ≤ n := by rw [(d1S_perm l).length_eq]; simpa using hn
  constructor
  · rintro ⟨i, hi⟩
    simp only [d1A_eq] at hi
    have hm : some (k, v) ∈ d1S l := by
      by_cases h : (i : ℕ) < (d1S l).length
      · rw [List.getD_eq_getElem _ _ h] at hi; rw [← hi]; exact List.getElem_mem h
      · rw [List.getD_eq_default _ _ (by omega)] at hi; cases hi
    obtain ⟨e, he, hk⟩ := List.mem_map.1 ((d1S_perm l).mem_iff.1 hm)
    simp only [toElem, Option.some.injEq, Prod.mk.injEq] at hk
    exact ⟨e, he, hk.1, hk.2⟩
  · rintro ⟨e, he, rfl, rfl⟩
    have hm : toElem e ∈ d1S l := (d1S_perm l).mem_iff.2 (List.mem_map_of_mem he)
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hm
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [d1A_eq]
    simp only [List.getD_eq_getElem _ _ hi, hie, toElem]
theorem d1A_dk (n : ℕ) (l : List (Ent w)) (hk : (l.map key).Nodup) : DistinctKeys (d1A n l) := by
  intro i j k v v' hi hj
  simp only [d1A_eq] at hi hj
  have hnd : ((l.mergeSort fun e e' => decide (key e ≤ key e')).map key).Nodup :=
    ((List.mergeSort_perm _ _).map key).nodup_iff.2 hk
  by_cases hi' : (i : ℕ) < (d1S l).length
  · by_cases hj' : (j : ℕ) < (d1S l).length
    · rw [List.getD_eq_getElem _ _ hi'] at hi
      rw [List.getD_eq_getElem _ _ hj'] at hj
      simp only [d1S, List.getElem_map, toElem, Option.some.injEq, Prod.mk.injEq] at hi hj
      have hl : (i : ℕ) < (l.mergeSort fun e e' => decide (key e ≤ key e')).length := by
        simpa [d1S] using hi'
      have hl' : (j : ℕ) < (l.mergeSort fun e e' => decide (key e ≤ key e')).length := by
        simpa [d1S] using hj'
      have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := j) (hi := by simpa using hl)
        (hj := by simpa using hl')).1 (by rw [List.getElem_map, List.getElem_map]; exact congrArg (fun x : OblivRAM.Word w => x.val) (hi.1.trans hj.1.symm))
      exact Fin.ext this
    · rw [List.getD_eq_default _ _ (by omega)] at hj; cases hj
  · rw [List.getD_eq_default _ _ (by omega)] at hi; cases hi
end blk0
section conc
open Headline.WOL
theorem d1L_keys (V wt : List (Ent w)) : ((d1L V wt).map key).Nodup :=
  (dedup_nodup_keys _).sublist (List.filter_sublist.map _)
end conc
end Headline.WIMrg
end
section
set_option autoImplicit false
namespace Headline.WRelR3
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
section restore
open Classical
theorem rst_sl_in {m₁ m₂ : ℕ} (E : ℕ → Prop) (xs : ℕ → WSys.XSt w 990 m₁ m₂)
    (ω : WS w 990 m₁ m₂ (WOL.WR w)) {i : ℕ} (h : E i) : (rst E xs ω).sl i = .real (xs i) := by
  simp only [rst, if_pos h]
end restore
section rel
open Classical OblivHT OblivHT2 Headline.WPre Headline.WIdealD Headline.XLoop Headline.PCorr Headline.Seg
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
def x0 : WSys.XSt w 990 m₁ m₂ := ⟨[], fun _ => none, fun _ => none, fun _ => Word.zero w, fun _ => Word.zero w, []⟩
end rel
end Headline.WRelR3
end
section
set_option autoImplicit false
namespace Headline.WRelR4
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
theorem heq_cast_app {V V' β : Type} (e : V = V') {f : V → β} {f' : V' → β} (h : HEq f f') (v' : V') :
    f (cast e.symm v') = f' v' := by
  subst e; cases h; rfl
section xshape
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
theorem sLevX_sk (c j : ℕ) (hj : j < a.L) (hx : ¬ p.xl c j = true) :
    (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j).V = Unit ∧
    HEq (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j).ν (PMF.pure ()) ∧
    HEq (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j).prog
      (pfD_sSkX a p O fP c j hj (by simpa using hx) (by omega)).prog := by
  unfold pfD_sLevX
  rw [PFormD.dite_pos _ _ hj]
  simp only [id]
  dsimp only [PFormD.ofEq]
  exact dite_neg_goal _ _ hx rfl HEq.rfl HEq.rfl
end xshape
end Headline.WRelR4
end
section
set_option autoImplicit false
namespace Headline.WRelR5
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WPre Headline.WRel Headline.PCorr Headline.Access Headline.Rebuild
variable {w : ℕ}
section xl
def StX (r r' : Regs w 1021) : Prop :=
  ∀ i : Fin (1021 + 3), 980 ≤ i.val → i ≠ pcR → i ≠ mdR → i ≠ gLo → i ≠ gHi → i ≠ lxR → r i = r' i
theorem stX_trans {r r' r'' : Regs w 1021} (h : StX r r') (h' : StX r' r'') : StX r r'' :=
  fun i a b c d e f => (h i a b c d e f).trans (h' i a b c d e f)
theorem setDS_hi (r : Regs w 1021) (s : DS w) (i : Fin (1021 + 3)) (h : 980 ≤ i.val) : setDS r s i = r i := by
  unfold setDS; rw [dif_neg (by omega)]
theorem gcnt_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : gcnt (nxL r j s) = gcnt r := by
  have e : ∀ i : Fin (1021 + 3), i = gLo ∨ i = gHi → nxL r j s i = r i := by
    intro i hi
    simp only [nxL, setPc, setLx]
    rcases hi with rfl | rfl <;>
      simp (config := {decide := true}) only [Function.update_apply, gLo, gHi, pcR, lxR, cR, if_false] <;>
      exact setDS_hi _ _ _ (by decide)
  unfold gcnt; rw [e gHi (Or.inr rfl), e gLo (Or.inl rfl)]
theorem stX_nxL (r : Regs w 1021) (j : ℕ) (s : DS w) : StX (nxL r j s) r := by
  intro i h1 h2 h3 h4 h5 h6
  simp only [nxL, setPc, setLx]
  rw [Function.update_of_ne h2, Function.update_of_ne h6, setDS_hi _ _ _ h1]
variable (NP : ℕ) (hNP : 0 < NP) (bP SpP : ℕ)
theorem ievl_itX (S : ℕ → Trace) (C xa0 xout j : ℕ) (hw : 1 ≤ w) (r : Regs w 1021) (m : Mem w) (t : Trace)
    (ds : DS w) (bh : Hist w) (D : Fin NP → Word w) (mL : Mem w) (i : ℕ) (hD : ∀ k : Fin NP, D k = mL k)
    (hA : xa0 + j < NP) (hg1 : ∀ e ∈ S i, e.2 < SpP) (hg2 : gcnt r + (S i).length ≤ C)
    (hpc : pcOf r + 1 < 2 ^ w) :
    ∃ r' ds' bh',
      (ievl NP hNP (itProg bP SpP C (qX xa0) (gX xout) j) (some (r, m, t), ds, bh) D S i).1 =
        (some (r', Function.update m (xout + j) (mL (xa0 + j)), t ++ (relT bP (S i) ++ [(true, xout + j)])),
          ds', bh') ∧
      (∀ k : Fin NP, (ievl NP hNP (itProg bP SpP C (qX xa0) (gX xout) j) (some (r, m, t), ds, bh) D S i).2.1 k =
        mL k) ∧
      StX r' r ∧ gcnt r' ≤ gcnt r + (S i).length ∧ r' lxR = Word.ofNat w (j + 1) ∧ pcOf r' = 0 ∧
      cntQ (itProg bP SpP C (qX (w := w) xa0) (gX xout) j) = 1 := by
  have hAR : AddrRun NP (qX (w := w) xa0 j) (getDS r) mL := by
    intro q hq
    simp only [qX, lexec, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact hA
  have hs : startU ((some (r, m, t), ds, bh) : CS w) = (some (r, m, t), getDS r, []) := rfl
  have e := ievl_dopProg NP hNP bP SpP S (qX xa0 j) C (some (r, m, t), ds, bh) D mL i hD (by rw [hs]; exact hAR)
  rw [hs] at e
  have hseg : seg S (qX (w := w) xa0 j) (getDS r) mL i = [(mL (xa0 + j), S i)] := rfl
  have hgk : gok SpP C (gcnt r) (seg S (qX (w := w) xa0 j) (getDS r) mL i) = true := by
    rw [hseg]; simp only [gok, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hg1, hg2⟩
  simp only at e
  rw [finD_ok bP SpP _ _ _ _ _ _ _ hgk] at e
  set R := dctl (qX (w := w) xa0 j) r (seg S (qX (w := w) xa0 j) (getDS r) mL i) with hR
  have hgR : getDS R = (lexec (qX (w := w) xa0 j) (getDS r) mL).1 :=
    getDS_dctl_seg hw S _ r mL i (allSt_qX xa0 j _ (bd_getDS r))
  have hhx : (getDS R).hx 0 = mL (xa0 + j) := by rw [hgR]; rfl
  obtain ⟨hst, hpcR, -⟩ := dctl_props (qX (w := w) xa0 j) r (seg S (qX (w := w) xa0 j) (getDS r) mL i)
    (by simpa [qX] using hpc)
  refine ⟨nxL R j (getDS R), (lexec (qX (w := w) xa0 j) (getDS r) mL).1,
    seg S (qX (w := w) xa0 j) (getDS r) mL i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold itProg
    rw [ievl_append_full, e.1]
    simp only [ievl, detU_some, Flat.glS, gX, hhx]
    simp only [hseg, trs, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
  · intro k
    unfold itProg
    rw [ievl_append_full]
    simp only [ievl]
    rw [e.2.1 k]; rfl
  · intro i h1 h2 h3 h4 h5 h6
    rw [stX_nxL R j _ i h1 h2 h3 h4 h5 h6]
    exact hst i h1 h2 h3 h4 h5
  · rw [gcnt_nxL]
    refine le_trans (gcnt_dctl_le _ _ _) ?_
    rw [hseg]; simp
  · simp only [nxL, setPc, setLx]
    rw [Function.update_of_ne (by decide), Function.update_self]
  · exact pc_nxL _ _ _
  · simp [itProg, cntQ_append, cntQ_dopProg, cntQ, qX, Dict.cnt]
def trX (bP xout j k i : ℕ) (S : ℕ → Trace) : Trace :=
  ((List.range k).map fun l => relT bP (S (i + l)) ++ [(true, xout + j + l)]).flatten
theorem wrX_zero (m mL : Mem w) (xa0 xout j : ℕ) : wrX m mL xa0 xout j 0 = m := by
  funext y; simp only [wrX]; rw [if_neg (by omega)]
theorem wrX_succ (m mL : Mem w) (xa0 xout j k : ℕ) :
    wrX (Function.update m (xout + j) (mL (xa0 + j))) mL xa0 xout (j + 1) k = wrX m mL xa0 xout j (k + 1) := by
  funext y; simp only [wrX]
  by_cases h1 : xout + (j + 1) ≤ y ∧ y < xout + (j + 1) + k
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : y = xout + j
    · subst h2; rw [Function.update_self, if_pos (by omega)]; congr 1; omega
    · rw [Function.update_of_ne h2, if_neg (by omega)]
theorem trX_succ (bP xout j k i : ℕ) (S : ℕ → Trace) :
    trX bP xout j (k + 1) i S = (relT bP (S i) ++ [(true, xout + j)]) ++ trX bP xout (j + 1) k (i + 1) S := by
  simp only [trX, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons, Nat.add_zero]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp]
  rw [show i + (l + 1) = i + 1 + l by omega, show xout + j + (l + 1) = xout + (j + 1) + l by omega]
theorem ievl_xl (S : ℕ → Trace) (C xa0 xout : ℕ) (hw : 1 ≤ w) : ∀ (k j : ℕ) (r : Regs w 1021) (m : Mem w)
    (t : Trace) (ds : DS w) (bh : Hist w) (D : Fin NP → Word w) (mL : Mem w) (i : ℕ),
    (∀ k : Fin NP, D k = mL k) → (∀ l < k, xa0 + j + l < NP) →
    gokT SpP C (gcnt r) ((List.range k).map fun l => S (i + l)) = true → pcOf r = 0 → j + k < 2 ^ w →
    ∃ r' ds' bh',
      (ievl NP hNP ((List.range' j k).flatMap (itProg bP SpP C (qX xa0) (gX xout))) (some (r, m, t), ds, bh)
          D S i).1 = (some (r', wrX m mL xa0 xout j k, t ++ trX bP xout j k i S), ds', bh') ∧
      (∀ k' : Fin NP, (ievl NP hNP ((List.range' j k).flatMap (itProg bP SpP C (qX xa0) (gX xout)))
          (some (r, m, t), ds, bh) D S i).2.1 k' = mL k') ∧
      StX r' r ∧ gcnt r' ≤ gcnt r + (((List.range k).map fun l => S (i + l)).map List.length).sum ∧
      (0 < k → r' lxR = Word.ofNat w (j + k)) ∧ pcOf r' = 0 ∧
      cntQ ((List.range' j k).flatMap (itProg bP SpP C (qX (w := w) xa0) (gX xout))) = k := by
  intro k
  induction k with
  | zero =>
    intro j r m t ds bh D mL i hD _ _ hpc _
    refine ⟨r, ds, bh, ?_, hD, fun _ _ _ _ _ _ _ => rfl, by simp, fun h => absurd h (by omega), hpc, rfl⟩
    simp [ievl, wrX_zero, trX]
  | succ k ih =>
    intro j r m t ds bh D mL i hD hA hg hpc hjk
    have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    simp only [List.range_succ_eq_map, List.map_cons, Nat.add_zero, gokT, Bool.and_eq_true,
      decide_eq_true_eq] at hg
    obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hg
    obtain ⟨r1, ds1, bh1, e1, e2, s1, g1, l1, p1, c1⟩ := ievl_itX NP hNP bP SpP S C xa0 xout j hw r m t ds bh D mL i hD
      (by simpa using hA 0 (by omega)) hg1 hg2 (by rw [hpc]; exact h1)
    have hrest : (List.map (fun l => S (i + l)) (List.map Nat.succ (List.range k))) =
        (List.range k).map fun l => S (i + 1 + l) := by
      simp only [List.map_map]; exact List.map_congr_left fun l _ => by simp only [Function.comp]; congr 1; omega
    rw [hrest] at hg3
    obtain ⟨r2, ds2, bh2, f1, f2, s2, g2, l2, p2, c2⟩ := ih (j + 1) r1 _ _ ds1 bh1 _ mL (i + 1) e2
      (fun l hl => by have := hA (l + 1) (by omega); omega)
      (gokT_mono SpP C _ _ _ (by omega) hg3) p1 (by omega)
    have hfl : (List.range' j (k + 1)).flatMap (itProg bP SpP C (qX (w := w) xa0) (gX xout)) =
        itProg bP SpP C (qX xa0) (gX xout) j ++ (List.range' (j + 1) k).flatMap (itProg bP SpP C (qX xa0) (gX xout)) := by
      rw [List.range'_succ, List.flatMap_cons]
    refine ⟨r2, ds2, bh2, ?_, ?_, stX_trans s2 s1, ?_, fun _ => ?_, p2, ?_⟩
    · rw [hfl, ievl_append_full, e1, c1, f1, wrX_succ, trX_succ, List.append_assoc]
    · intro k'
      rw [hfl, ievl_append_full, e1, c1]
      exact f2 k'
    · refine le_trans g2 ?_
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.sum_cons, hrest]
      simp only [Nat.add_zero]
      omega
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have : r2 = r1 := by
          have := f1
          simp only [List.range'_zero, List.flatMap_nil, ievl, Prod.mk.injEq, Option.some.injEq] at this
          exact this.1.1.symm
        rw [this, l1]
      · rw [l2 hk]; congr 1; omega
    · rw [hfl, cntQ_append, c1, c2]; omega
end xl
section run1
theorem pcD_some (O : Oracle w) (c : GCallS w 990) (f : ℕ)
    (pre post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (t : Fin f → Tape.Coin c.M)
    (rh : Regs w 1021) (mh : Mem w) (ri : Regs w 990) (mi : Mem w) (ti : Trace)
    (hd : Tape.detRun c.M O f t (rd hC9 (pre rh mh).1) (view c.base c.Sp (pre rh mh).2.1) = some (ri, mi, ti))
    (hg1 : ∀ e ∈ ti, e.2 < c.Sp) (hg2 : gcnt (pre rh mh).1 + ti.length ≤ c.C) :
    pcD O c f pre post t rh mh =
      some ((post (gpost c (pre rh mh).1 ri ti.length) (merge c.base c.Sp (pre rh mh).2.1 mi)).1,
        (post (gpost c (pre rh mh).1 ri ti.length) (merge c.base c.Sp (pre rh mh).2.1 mi)).2.1,
        (pre rh mh).2.2 ++ (relT c.base ti ++
          (post (gpost c (pre rh mh).1 ri ti.length) (merge c.base c.Sp (pre rh mh).2.1 mi)).2.2)) := by
  unfold pcD; rw [hd]; simp only; rw [if_pos ⟨hg1, hg2⟩]
end run1
end Headline.WRelR5
end
section
set_option autoImplicit false
namespace Headline.WRelR6
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WPre Headline.WRel Headline.PCorr Headline.Access Headline.Rebuild Headline.WRelR5
variable {w : ℕ}
section ext1
variable (a : APar w) (p : RPar w)
noncomputable def preE (j : ℕ) (r : Regs w 1021) (m : Mem w) : Regs w 1021 × Mem w × Trace :=
  (ldE (setLx (ldW (a.csb j) r m 990) 990), m, ldTr (a.csb j) 990)
def postE (r : Regs w 1021) (m : Mem w) : Regs w 1021 × Mem w × Trace := (r, m, [])
theorem rd_preE (j : ℕ) (r : Regs w 1021) (m : Mem w) (xr : Regs w 990)
    (hxr : ∀ k : Fin (990 + 3), 3 ≤ k.val → xr k = m (a.csb j + (k.val - 3))) :
    rd hC9 (preE a j r m).1 = setIn xr OblivHT.extractCmd := by
  simp only [preE, ldE]
  rw [rd_setG hC9 (le_refl 990), WRelF.rd_setPh', WRelF.rd_setIn']
  funext i
  simp only [setIn]
  split_ifs with hi
  · rfl
  rw [rd_setLx]
  simp only [rd, ldW, Fin.val_castLE]
  rw [if_pos ⟨by omega, by have := i.isLt; omega⟩, hxr i (by omega)]
theorem gcnt_preE (j : ℕ) (r : Regs w 1021) (m : Mem w) : gcnt (preE a j r m).1 = 0 := by
  simp only [preE, ldE]; exact gcnt_setG _ 0 (by positivity)
theorem pcD_ext (O : Oracle w) (c' j : ℕ) (fE : ℕ → ℕ) (τ : Fin (fE j) → Tape.Coin (cExt a p c' j).M)
    (r : Regs w 1021) (m : Mem w) (xr : Regs w 990) (xm : Mem w)
    (hxr : ∀ k : Fin (990 + 3), 3 ≤ k.val → xr k = m (a.csb j + (k.val - 3)))
    (hxm : xm = view (a.cbase j) (a.cSp j) m) (r3 : Regs w 990) (mem3 : Mem w) (te : Trace)
    (hd : Tape.detRun (cExt a p c' j).M O (fE j) τ (setIn xr OblivHT.extractCmd) xm = some (r3, mem3, te))
    (hg1 : ∀ e ∈ te, e.2 < a.cSp j) (hg2 : te.length ≤ p.cCE j) :
    pcD O (cExt a p c' j) (fE j) (preE a j) postE τ r m =
      some (gpost (cExt a p c' j) (preE a j r m).1 r3 te.length, merge (a.cbase j) (a.cSp j) m mem3,
        ldTr (a.csb j) 990 ++ relT (a.cbase j) te) := by
  have hd' : Tape.detRun (cExt a p c' j).M O (fE j) τ (rd hC9 (preE a j r m).1)
      (view (cExt a p c' j).base (cExt a p c' j).Sp (preE a j r m).2.1) = some (r3, mem3, te) := by
    have e : view (cExt a p c' j).base (cExt a p c' j).Sp (preE a j r m).2.1 = xm := hxm.symm
    rw [rd_preE a j r m xr hxr, e]; exact hd
  rw [pcD_some O (cExt a p c' j) (fE j) (preE a j) postE τ r m r3 mem3 te hd' hg1
    (by rw [gcnt_preE]; show 0 + te.length ≤ p.cCE j; omega)]
  simp [postE, preE, cExt]
def HF (r' r : Regs w 1021) : Prop :=
  ∀ i : Fin (1021 + 3), 993 ≤ i.val → i ≠ phR → i ≠ lxR → i ≠ lvR → i ≠ gLo → i ≠ gHi → r' i = r i
theorem hf_refl (r : Regs w 1021) : HF r r := fun _ _ _ _ _ _ _ => rfl
theorem hf_trans {r r' r'' : Regs w 1021} (h : HF r'' r') (h' : HF r' r) : HF r'' r :=
  fun i a b c d e f => (h i a b c d e f).trans (h' i a b c d e f)
theorem hf_setPh (r : Regs w 1021) (k : ℕ) : HF (setPh r k) r := by
  intro i _ h _ _ _ _; simp only [setPh]; rw [Function.update_of_ne h]
theorem hf_setLv (r : Regs w 1021) (k : ℕ) : HF (setLv r k) r := by
  intro i _ _ _ h _ _; simp only [setLv]; rw [Function.update_of_ne h]
theorem hf_gpostE (c' j : ℕ) (r : Regs w 1021) (m : Mem w) (r3 : Regs w 990) (k : ℕ) :
    HF (gpost (cExt a p c' j) (preE a j r m).1 r3 k) r := by
  intro i h0 h1 h2 h3 h4 h5
  simp only [gpost, cExt, preE, ldE, setLx, setLv, setPh, setG]
  rw [Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h1,
    Function.update_of_ne h5, Function.update_of_ne h4, ext_hi _ _ _ (by omega),
    Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h1]
  simp only [setIn]
  rw [dif_neg (by omega), Function.update_of_ne h2]
  simp only [ldW]
  rw [if_neg (by omega)]
theorem preE_hi (j : ℕ) (r : Regs w 1021) (m : Mem w) (i : Fin (1021 + 3)) (h0 : 993 ≤ i.val)
    (h1 : i ≠ phR) (h2 : i ≠ lxR) (h4 : i ≠ gLo) (h5 : i ≠ gHi) : (preE a j r m).1 i = r i := by
  simp only [preE, ldE, setLx, setPh, setG]
  rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h1]
  simp only [setIn]
  rw [dif_neg (by omega), Function.update_of_ne h2]
  simp only [ldW]
  rw [if_neg (by omega)]
theorem lvX (j : ℕ) (r : Regs w 1021) (m : Mem w) (r3 : Regs w 990) (k : ℕ) :
    setG (ext (preE a j r m).1 r3) k lvR = r lvR := by
  simp only [setG]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), ext_hi _ _ _ (by decide)]
  exact preE_hi a j r m lvR (by decide) (by decide) (by decide) (by decide) (by decide)
theorem ph_gpostE (c' j : ℕ) (r : Regs w 1021) (m : Mem w) (r3 : Regs w 990) (k : ℕ) (hw : 16 < 2 ^ w) :
    phOf (gpost (cExt a p c' j) (preE a j r m).1 r3 k) = 16 := by
  simp only [gpost, cExt]
  unfold phOf
  rw [ph_setLx]
  exact (ph_setLv _ _).trans (ph_set _ hw)
theorem lv_gpostE (c' j : ℕ) (r : Regs w 1021) (m : Mem w) (r3 : Regs w 990) (k : ℕ)
    (hl : lvOf r + 1 < 2 ^ w) :
    lvOf (gpost (cExt a p c' j) (preE a j r m).1 r3 k) = lvOf r + 1 := by
  have e : lvOf (setG (ext (preE a j r m).1 r3) (gcnt (preE a j r m).1 + k)) = lvOf r := by
    unfold lvOf; rw [lvX]
  simp only [gpost, cExt]
  rw [e]
  have e2 : ∀ Y : Regs w 1021, lvOf (setLx Y 0) = lvOf Y := fun Y => by
    unfold lvOf; simp only [setLx]; rw [Function.update_of_ne (by decide)]
  rw [e2, lv_set _ hl]
end ext1
section chain
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c' : ℕ)
theorem levProg_xl (j : ℕ) (hj : j < a.L) (hx : p.xl c' j = true)
    (v : (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' j).V) :
    (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' j).prog v =
      [PIns.up (detU fun r m => (xlU a p r, m, []))] ++
        [PIns.up (pcU O (cExt a p c' j) (fE j) (preE a j) postE (xtp a p O hw fP hlay fE hLw hcCE c' j hj hx v))] := by
  obtain ⟨e, -, h⟩ := WRelR4.sLevX_xl a p O hw fP hlay fE hLw hcCE c' j hj hx
  have := WRelR4.heq_cast_app e h (cast e v)
  rw [cast_cast, cast_eq] at this
  rw [this]; rfl
theorem levProg_sk (j : ℕ) (hj : j < a.L) (hx : ¬ p.xl c' j = true)
    (v : (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' j).V) :
    (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' j).prog v = [PIns.up (detU fun r m => (xlU a p r, m, []))] := by
  obtain ⟨e, -, h⟩ := WRelR4.sLevX_sk a p O hw fP hlay fE hLw hcCE c' j hj hx
  have := WRelR4.heq_cast_app e h (cast e v)
  rw [cast_cast, cast_eq] at this
  rw [this]; rfl
theorem xtN_lt (k : ℕ) (v : (dXc a p O hw fP hlay fE hLw hcCE c' (k + 1)).V) (j : ℕ) (hj : j < a.L)
    (hx : p.xl c' j = true) (hjk : j < k) :
    xtN a p O hw fP hlay fE hLw hcCE c' (k + 1) v j hj hx = xtN a p O hw fP hlay fE hLw hcCE c' k v.1 j hj hx := by
  show (if h : k = j then _ else _) = _
  rw [dif_neg (by omega)]
theorem xtN_eq (k : ℕ) (v : (dXc a p O hw fP hlay fE hLw hcCE c' (k + 1)).V) (hj : k < a.L)
    (hx : p.xl c' k = true) :
    xtN a p O hw fP hlay fE hLw hcCE c' (k + 1) v k hj hx = xtp a p O hw fP hlay fE hLw hcCE c' k hj hx v.2 := by
  show (if h : k = k then _ else _) = _
  rw [dif_pos rfl]
theorem hf_ctr {r' r : Regs w 1021} (h : HF r' r) : ctrOf r' = ctrOf r := by
  have e1 : r' ctLo = r ctLo := h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 : r' ctHi = r ctHi := h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold ctrOf; rw [e1, e2]
theorem xlU_xl (r : Regs w 1021) (hl : lvOf r < a.L) (hx : p.xl (ctrOf r) (lvOf r) = true) :
    xlU a p r = setPh r 17 := by
  simp only [xlU, if_pos hl, hx, if_true]
theorem xlU_sk (r : Regs w 1021) (hl : lvOf r < a.L) (hx : ¬ p.xl (ctrOf r) (lvOf r) = true) :
    xlU a p r = setLv r (lvOf r + 1) := by
  simp only [xlU, if_pos hl]; rw [if_neg hx]
def trN (te : ℕ → Trace) (k : ℕ) : Trace :=
  ((List.range k).filter fun j => p.xl c' j).flatMap fun j => ldTr (a.csb j) 990 ++ relT (a.cbase j) (te j)
theorem trN_succ (te : ℕ → Trace) (k : ℕ) :
    trN a p c' te (k + 1) = trN a p c' te k ++
      (if p.xl c' k = true then ldTr (a.csb k) 990 ++ relT (a.cbase k) (te k) else []) := by
  unfold trN
  rw [List.range_succ, List.filter_append, List.flatMap_append]
  by_cases hx : p.xl c' k = true
  · simp [hx]
  · simp [hx]
theorem mrgN_lev (hL : WRelF.LayL a) (m0 : Mem w) (mem3 : ℕ → Mem w) :
    ∀ k j, k ≤ j → ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j → mrgN a p c' m0 mem3 k y = m0 y
  | 0, _, _, _, _, _ => rfl
  | k + 1, j, hkj, y, h1, h2 => by
    have ih := mrgN_lev hL m0 mem3 k j (by omega) y h1 h2
    simp only [mrgN]
    split_ifs
    · simp only [merge]
      have := hL.2 j k (by omega) y h1 h2
      have := hL.1 k
      rw [if_neg (by omega)]; exact ih
    · exact ih
theorem ievl_levX (r : Regs w 1021) (m : Mem w) (t : Trace) (ds : DS w) (bh : Hist w) (D : Fin a.NP → Word w)
    (S : ℕ → Trace) (i j : ℕ) (τ : Fin (fE j) → Tape.Coin (cExt a p c' j).M) :
    ievl a.NP a.hNP ([PIns.up (detU fun r m => (xlU a p r, m, []))] ++
        [PIns.up (pcU O (cExt a p c' j) (fE j) (preE a j) postE τ)]) (some (r, m, t), ds, bh) D S i =
      (((pcD O (cExt a p c' j) (fE j) (preE a j) postE τ (xlU a p r) m).map
        fun y => (y.1, y.2.1, t ++ [] ++ y.2.2), ds, bh), D, [], []) := rfl
theorem ievl_dX (hL : WRelF.LayL a) (r0 : Regs w 1021) (m0 : Mem w) (t0 : Trace) (ds : DS w) (bh : Hist w)
    (D : Fin a.NP → Word w) (S : ℕ → Trace) (xr r3 : ℕ → Regs w 990) (mem3 : ℕ → Mem w) (te : ℕ → Trace)
    (hph : phOf r0 = 16) (hlv0 : lvOf r0 = 0) (hct : ctrOf r0 = c') :
    ∀ (k : ℕ) (hk : k ≤ a.L) (v : (dXc a p O hw fP hlay fE hLw hcCE c' k).V) (i : ℕ),
      (∀ j (hj : j < k) (hx : p.xl c' j = true),
        (∀ q : Fin (990 + 3), 3 ≤ q.val → xr j q = m0 (a.csb j + (q.val - 3))) ∧
        Tape.detRun (cExt a p c' j).M O (fE j) (xtN a p O hw fP hlay fE hLw hcCE c' k v j (by omega) hx)
          (setIn (xr j) OblivHT.extractCmd) (view (a.cbase j) (a.cSp j) m0) = some (r3 j, mem3 j, te j) ∧
        (∀ e ∈ te j, e.2 < a.cSp j) ∧ (te j).length ≤ p.cCE j) →
      ∃ rk, ievl a.NP a.hNP ((dXc a p O hw fP hlay fE hLw hcCE c' k).prog v) (some (r0, m0, t0), ds, bh) D S i =
          ((some (rk, mrgN a p c' m0 mem3 k, t0 ++ trN a p c' te k), ds, bh), D, [], []) ∧
        phOf rk = 16 ∧ lvOf rk = k ∧ HF rk r0 := by
  intro k
  induction k with
  | zero =>
    intro _ v i _
    refine ⟨r0, ?_, hph, hlv0, hf_refl r0⟩
    simp [trN, mrgN]; rfl
  | succ k ih =>
    intro hk v i hX
    obtain ⟨rk, e1, hp1, hl1, hf1⟩ := ih (by omega) v.1 i (fun j hj hx => by
      have := hX j (by omega) hx
      rwa [xtN_lt a p O hw fP hlay fE hLw hcCE c' k v j _ hx hj] at this)
    have hprog : (dXc a p O hw fP hlay fE hLw hcCE c' (k + 1)).prog v =
        (dXc a p O hw fP hlay fE hLw hcCE c' k).prog v.1 ++
          (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' k).prog v.2 := rfl
    have hkL : k < a.L := by omega
    have hctk : ctrOf rk = c' := (hf_ctr hf1).trans hct
    rw [hprog, ievl_append_full, e1]
    by_cases hx : p.xl c' k = true
    · rw [levProg_xl a p O hw fP hlay fE hLw hcCE c' k hkL hx, ievl_levX,
        xlU_xl a p rk (by rw [hl1]; exact hkL) (by rw [hl1, hctk]; exact hx)]
      obtain ⟨hxr, hd, hg1, hg2⟩ := hX k (by omega) hx
      rw [xtN_eq a p O hw fP hlay fE hLw hcCE c' k v hkL hx] at hd
      have hm := mrgN_lev a p c' hL m0 mem3 k k le_rfl
      have hxr' : ∀ q : Fin (990 + 3), 3 ≤ q.val → xr k q = mrgN a p c' m0 mem3 k (a.csb k + (q.val - 3)) := by
        intro q hq
        have := hL.1 k
        rw [hm _ (by omega) (by have := q.isLt; omega)]; exact hxr q hq
      have hxm : view (a.cbase k) (a.cSp k) m0 = view (a.cbase k) (a.cSp k) (mrgN a p c' m0 mem3 k) := by
        funext y; simp only [view]
        split_ifs with hy
        · have := hL.1 k
          rw [hm _ (by omega) (by omega)]
        · rfl
      rw [pcD_ext a p O c' k fE _ (setPh rk 17) (mrgN a p c' m0 mem3 k) (xr k) _ hxr' hxm (r3 k) (mem3 k) (te k) hd hg1 hg2]
      have hlk : lvOf (setPh rk 17) + 1 < 2 ^ w := by rw [lv_setPh, hl1]; omega
      refine ⟨gpost (cExt a p c' k) (preE a k (setPh rk 17) (mrgN a p c' m0 mem3 k)).1 (r3 k) (te k).length,
        ?_, ph_gpostE a p c' k _ _ _ _ (by omega), ?_,
        hf_trans (hf_gpostE a p c' k _ _ _ _) (hf_trans (hf_setPh rk 17) hf1)⟩
      · simp only [Option.map_some, mrgN, hx, if_true, trN_succ, List.append_nil, List.nil_append,
          List.append_assoc]
      · rw [lv_gpostE a p c' k _ _ _ _ hlk, lv_setPh, hl1]
    · rw [levProg_sk a p O hw fP hlay fE hLw hcCE c' k hkL hx, ievl_up, ievl_nil, detU_some,
        xlU_sk a p rk (by rw [hl1]; exact hkL) (by rw [hl1, hctk]; exact hx)]
      refine ⟨setLv rk (lvOf rk + 1), ?_, by rw [ph_setLv]; exact hp1, ?_, hf_trans (hf_setLv rk _) hf1⟩
      · simp only [mrgN, hx, if_false, Bool.false_eq_true, trN_succ, List.append_nil, List.nil_append]
      · rw [lv_set _ (by rw [hl1]; omega), hl1]
end chain
section kf
def KF (r' r : Regs w 1021) : Prop :=
  r' deadR = r deadR ∧ r' ctLo = r ctLo ∧ r' ctHi = r ctHi ∧ r' anR = r anR
theorem kf_trans {r r' r'' : Regs w 1021} (h : KF r'' r') (h' : KF r' r) : KF r'' r :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩
theorem kf_upd (r : Regs w 1021) (i : Fin (1021 + 3)) (v : Word w) (h1 : i ≠ deadR) (h2 : i ≠ ctLo)
    (h3 : i ≠ ctHi) (h4 : i ≠ anR) : KF (Function.update r i v) r :=
  ⟨Function.update_of_ne h1.symm _ _, Function.update_of_ne h2.symm _ _, Function.update_of_ne h3.symm _ _,
    Function.update_of_ne h4.symm _ _⟩
theorem kf_of_stX {r' r : Regs w 1021} (h : StX r' r) : KF r' r :=
  ⟨h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
theorem kf_ok {c : ℕ} {r' r : Regs w 1021} (h : KF r' r) (ho : Ok c r) : Ok c r' := by
  refine ⟨fun hd => ho.1 ?_, ?_⟩
  · unfold IsDead at *; rwa [h.1] at hd
  · rw [← ho.2]; unfold ctrOf; rw [h.2.1, h.2.2.1]
theorem kf_setPh (r : Regs w 1021) (k : ℕ) : KF (setPh r k) r := kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem kf_setLx (r : Regs w 1021) (k : ℕ) : KF (setLx r k) r := kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem kf_setLv (r : Regs w 1021) (k : ℕ) : KF (setLv r k) r := kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem kf_setPc (r : Regs w 1021) (k : ℕ) : KF (setPc r k) r := kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem kf_setMd (r : Regs w 1021) (k : ℕ) : KF (setMd r k) r := kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem kf_r10U (r : Regs w 1021) : KF (r10U r) r := by
  unfold r10U
  exact kf_trans (kf_setMd _ _) (kf_trans (kf_setPc _ _) (kf_trans (kf_setLx _ _) (kf_setPh _ _)))
theorem kf_saveG (r : Regs w 1021) : KF (saveG r) r := by
  unfold saveG
  exact kf_trans (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide))
    (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide))
theorem kf_spR (r : Regs w 1021) : KF (spR r) r := by
  unfold spR
  exact kf_trans (kf_setPh _ _) (kf_trans (kf_setLx _ _) (kf_saveG _))
theorem kf_setIdx (r : Regs w 1021) (k : ℕ) : KF (PerfORAM.EmbedR.setIdx r k) r := by
  unfold PerfORAM.EmbedR.setIdx
  exact kf_trans (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide))
    (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide))
theorem kf_zW (r : Regs w 1021) : KF (zW r 990) r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [zW, ldW] <;> rw [if_neg (by decide)]
theorem kf_cpreR (k : ℕ) (r : Regs w 1021) : KF (cpreR k r) r := by
  unfold cpreR CPhase.cpre
  exact kf_trans (kf_setPh _ _) (kf_trans (kf_setIdx _ _) (kf_trans
    (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)) (kf_trans
    (kf_upd _ _ _ (by decide) (by decide) (by decide) (by decide)) (kf_trans (kf_setLx _ _) (kf_zW _)))))
end kf
section comp
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c' : ℕ)
noncomputable def rB (r : Regs w 1021) : Regs w 1021 :=
  setLv (setLx (setPh (PerfORAM.EmbedR.setIdx (cpreR 14 (spR (setLx (setLx (setPh r 13) 0) 990)))
    (p.cA c').length) 16) 0) 0
noncomputable def mB (vA : OblivCircuit.Circuit.Tape (p.cA c')) (r : Regs w 1021) (m : Mem w) : Mem w :=
  OblivCircuit.Circuit.run (p.cA c') vA (svMem a.sbP (setLx (setPh r 13) 0) m 990)
theorem ievl_pB (vA : OblivCircuit.Circuit.Tape (p.cA c')) (r : Regs w 1021) (m : Mem w) (t : Trace)
    (ds : DS w) (bh : Hist w) (D : Fin a.NP → Word w) (S : ℕ → Trace) (i : ℕ) :
    ievl a.NP a.hNP (pB a p c' vA) (some (r, m, t), ds, bh) D S i =
      ((some (rB p c' r, mB a p c' vA r m,
        t ++ (svTr a.sbP 990 ++ PerfORAM.EmbedR.circTrace (p.cA c'))), ds, bh), D, [], []) := by
  simp only [pB, List.singleton_append, ievl_up, detU_some, ievl_nil, List.append_nil, List.nil_append,
    List.append_assoc]
  rfl
theorem ievl_pD (vB : OblivCircuit.Circuit.Tape (p.cB c')) (r : Regs w 1021) (m : Mem w) (t : Trace)
    (ds : DS w) (bh : Hist w) (D : Fin a.NP → Word w) (S : ℕ → Trace) (i : ℕ) :
    ievl a.NP a.hNP (pD a p c' vB) (some (r, m, t), ds, bh) D S i =
      ((some (setLx (setPh (PerfORAM.EmbedR.setIdx (cpreR 19 (xlU a p r)) (p.cB c').length) 21) 0,
        OblivCircuit.Circuit.run (p.cB c') vB m,
        t ++ PerfORAM.EmbedR.circTrace (p.cB c')), ds, bh), D, [], []) := by
  simp only [pD, List.singleton_append, ievl_up, detU_some, ievl_nil, List.append_nil, List.nil_append,
    List.append_assoc]
theorem kf_rB (r : Regs w 1021) : KF (rB p c' r) r := by
  unfold rB
  exact kf_trans (kf_setLv _ _) (kf_trans (kf_setLx _ _) (kf_trans (kf_setPh _ _) (kf_trans (kf_setIdx _ _)
    (kf_trans (kf_cpreR _ _) (kf_trans (kf_spR _) (kf_trans (kf_setLx _ _) (kf_trans (kf_setLx _ _)
      (kf_setPh _ _))))))))
theorem ph_rB (r : Regs w 1021) (hw : 16 < 2 ^ w) : phOf (rB p c' r) = 16 := by
  unfold rB; rw [ph_setLv]; unfold phOf; rw [ph_setLx]; exact ph_set _ hw
theorem lv_rB (r : Regs w 1021) : lvOf (rB p c' r) = 0 := by
  unfold rB; exact lv_set _ (Nat.two_pow_pos w)
theorem pc_r10U (r : Regs w 1021) : pcOf (r10U r) = 0 := by
  unfold r10U pcOf setMd setPc
  rw [Function.update_of_ne (by decide), Function.update_self]
  simp [Word.ofNat]
theorem ievl_seq (p q : List (PIns (CS w) w)) (s : CS w) (D : Fin a.NP → Word w) (S : ℕ → Trace) (i : ℕ)
    (s1 : CS w) (D1 : Fin a.NP → Word w) (h1 : (ievl a.NP a.hNP p s D S i).1 = s1)
    (h2 : (ievl a.NP a.hNP p s D S i).2.1 = D1) :
    (ievl a.NP a.hNP (p ++ q) s D S i).1 = (ievl a.NP a.hNP q s1 D1 S (i + cntQ p)).1 ∧
      (ievl a.NP a.hNP (p ++ q) s D S i).2.1 = (ievl a.NP a.hNP q s1 D1 S (i + cntQ p)).2.1 := by
  rw [ievl_append_full, h1, h2]; exact ⟨rfl, rfl⟩
end comp
section frame
theorem mrgN_out (a : APar w) (p : RPar w) (c' : ℕ) (m0 : Mem w) (mem3 : ℕ → Mem w) (y : ℕ) :
    ∀ k, (∀ j < k, p.xl c' j = true → y < a.cbase j ∨ a.cbase j + a.cSp j ≤ y) → mrgN a p c' m0 mem3 k y = m0 y
  | 0, _ => rfl
  | k + 1, h => by
    have ih := mrgN_out a p c' m0 mem3 y k (fun j hj hx => h j (by omega) hx)
    simp only [mrgN]
    split_ifs with hx
    · simp only [merge]
      rw [if_neg (by have := h k (by omega) hx; omega)]; exact ih
    · exact ih
theorem svMem_out (sb : ℕ) (r : Regs w 1021) (m : Mem w) (y : ℕ) (h : y < sb ∨ sb + 990 ≤ y) :
    svMem sb r m 990 y = m y := by
  simp only [svMem]; rw [if_neg (by omega)]
theorem wrX_out (m mL : Mem w) (xa0 xout k y : ℕ) (h : y < xout ∨ xout + k ≤ y) :
    wrX m mL xa0 xout 0 k y = m y := by
  simp only [wrX]; rw [if_neg (by omega)]
end frame
theorem gcnt_r10U (r : Regs w 1021) : gcnt (r10U r) = gcnt r := by
  simp only [r10U, setMd, setPc, setLx, setPh, gcnt]
  simp (config := {decide := true}) only [Function.update_apply, gLo, gHi, phR, lxR, pcR, mdR, cR, if_false]
end Headline.WRelR6
end
section
set_option autoImplicit false
namespace Headline.WRelR7
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WIdealD Headline.WPre Headline.WRel Headline.PCorr Headline.Access Headline.Rebuild Headline.WRelF Headline.WOram Headline.WSched Headline.HSched Headline.DView Headline.Contr Headline.WMark Headline.WDoom Headline.WSeg Headline.WSim Headline.WRelR3 Headline.WRelGM Headline.WRelR5
variable {w : ℕ}
section bld
theorem arr_congr (m m' : Mem w) (base len : ℕ) (h : ∀ y, base ≤ y → y < base + 3 * len → m' y = m y) :
    arr m' base len = arr m base len := by
  unfold arr
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  funext k
  simp only [entAt]
  exact h _ (by omega) (by have := k.isLt; omega)
end bld
end Headline.WRelR7
end
section
set_option autoImplicit false
namespace Headline.WRelR9
open OblivRAM OblivHT OblivHT2 OblivRAMLib Headline.WOram Headline.WSim Headline.WDoom Headline.WReach Headline.WSched Headline.HSched Headline.WRel Headline.WRelF
variable {w K m₁ m₂ : ℕ}
section xguard
variable (P : WPar w K m₁ m₂) (O : Oracle w)
theorem reach_costE {Cb Cl Ce : ℝ} {Sp : ℕ} (X : ℕ)
    (hc : HTCostX (P.n X) m₁ m₂ (P.M X) (P.fu X) Cb Cl Ce Sp) (x : WSys.XSt w K m₁ m₂)
    (hx : Reach P O X x) (r3 : Regs w K) (mem3 : Mem w) (te : Trace)
    (h : some (r3, mem3, te) ∈ ((P.M X).run O (P.fu X) (setIn x.r extractCmd) x.mem).support) :
    (te.length : ℝ) ≤ Ce ∧ ∀ e ∈ te, e.2 < Sp := by
  obtain ⟨I, qs, r1, mem1, hb, h1, h2, hl⟩ := hx
  have hs : some (x.tb, x.S₁, x.S₂, x.h, readArr (P.n X) mem3, te) ∈
      (realWithX m₁ m₂ (P.M X) (P.fu X) O (advQ I qs) qs.length 1).support := by
    simp only [realWithX, PMF.mem_support_bind_iff]
    refine ⟨some (r1, mem1, x.tb), by simpa [advQ] using hb, ?_⟩
    dsimp only
    rw [← h1, ← h2]
    simp only [PMF.mem_support_bind_iff]
    refine ⟨some (x.r, x.mem, x.h), hl, ?_⟩
    simp only [PMF.support_map, Set.mem_image]
    exact ⟨some (r3, mem3, te), h, rfl⟩
  have := hc O (advQ I qs) qs.length 1 _ hs
  exact ⟨this.2.2.1, fun e he => this.2.2.2 e (List.mem_append_right _ he)⟩
end xguard
section xguardW
open Headline.WRelR3 Headline.Access Headline.Dict Headline.WIdeal
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
theorem hgE_of (c : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodR a Pb b O A n M fu Tl Sim κ mU mν mG c xe ue ω x)
    (Sp' C' : ℕ → ℕ)
    (hcost : ∀ j < a.L, a.full c j = true → xe j = true → ∃ (Cb Cl Ce : ℝ) (Sp : ℕ),
      HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j)) (fu (bt b.KL (c / b.P0) j))
        Cb Cl Ce Sp ∧ Ce ≤ (C' j : ℝ) ∧ Sp ≤ Sp' j) :
    ∀ j < a.L, a.full c j = true → xe j = true →
      (∀ e ∈ ω.r.pend (bt b.KL (c / b.P0) j), e.2 < Sp' j) ∧
        (ω.r.pend (bt b.KL (c / b.P0) j)).length ≤ C' j := by
  intro j hj hf hx
  obtain ⟨xs, hRc, hRec, -⟩ := hG
  obtain ⟨rh, mh, t, ds, bh, hx0, -⟩ := hRc
  obtain ⟨⟨hsl0, -, r3, mem3, te, hd, -, hpe⟩, hSl⟩ := hRec j hj hf hx
  obtain ⟨y, hy, -, -, hre, -⟩ := hSl rh mh t ds bh hx0
  have hEL : EL a b c a.L xe (bt b.KL (c / b.P0) j) := ⟨j, hj, hf, hx, rfl⟩
  rw [rst_sl_in _ xs ω hEL] at hy
  cases hy
  obtain ⟨Cb, Cl, Ce, Sp, hc, hCe, hSp⟩ := hcost j hj hf hx
  have hsup : some (r3, mem3, te) ∈ ((M (bt b.KL (c / b.P0) j)).run O (fu (bt b.KL (c / b.P0) j))
      (setIn (xs (bt b.KL (c / b.P0) j)).r extractCmd) (xs (bt b.KL (c / b.P0) j)).mem).support := by
    rw [Tape.run_tape]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, PMF.mem_support_uniformOfFintype _, hd⟩
  obtain ⟨h1, h2⟩ := reach_costE (WPW Pb A n M fu Tl Sim κ mU mν mG) O _ hc _ hre r3 mem3 te hsup
  rw [hpe]
  refine ⟨fun e he => by have := h2 e he; omega, ?_⟩
  have : (te.length : ℝ) ≤ (C' j : ℝ) := le_trans h1 hCe
  exact_mod_cast this
end xguardW
end Headline.WRelR9
end
section
set_option autoImplicit false
namespace Headline.WRelR10
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.WRelI Headline.WRelR Headline.WRelQ Headline.Access Headline.Rebuild Headline.HInst Headline.HBud Headline.RInst Headline.GRun
section img
open Headline.Dict Headline.Contr Headline.CCall
variable {w m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : Contr.RCon a p m₁ m₂)
theorem img_gen (c' lv cD bB nE : ℕ) (hlv : R.lvD = lv) (hcD : R.cD c' = cD) (hxB : R.xB = bB)
    (hnE : R.nEo c' = nE) (hxa : p.xa0 = 0) (hsb : a.sbP + 990 ≤ p.xout) (hfit : bB + 3 * nE ≤ p.nX)
    (hlA : lA lv ≤ bB) (mL : Mem w) (V : List (Ent w)) (rr : Regs w 1021) (m : Mem w)
    (hR : Rep mL lv cD bB nE (V ++ arr mL bB nE)) :
    arr (svMem a.sbP rr (WRelR5.wrX m mL p.xa0 p.xout 0 p.nX) 990) (p.xout + R.xB) (R.nEo c') = arr mL bB nE ∧
      ∀ k, (vImg a p R c' (svMem a.sbP rr (WRelR5.wrX m mL p.xa0 p.xout 0 p.nX) 990)).find? (fk k) =
        (V ++ arr mL bB nE).find? (fk k) := by
  have hcell : ∀ b, b < p.nX → svMem a.sbP rr (WRelR5.wrX m mL p.xa0 p.xout 0 p.nX) 990 (p.xout + b) = mL b := by
    intro b hb
    unfold svMem WRelR5.wrX
    rw [if_neg (by omega), if_pos (by omega), hxa]
    congr 1; omega
  refine ⟨?_, fun k => ?_⟩
  · rw [hxB, hnE]
    unfold arr
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    funext q
    unfold entAt
    have := hcell (bB + 3 * j + q) (by have := q.isLt; omega)
    rw [← this]; congr 1; omega
  · have hcell' := hcell
    rw [hxa] at hcell'
    rw [← hR.2 k]
    unfold vImg dview
    rw [hlv, hcD, hxB, hnE, hxa, Nat.zero_add]
    congr 2
    · refine viewL_congr _ _ _ fun j _ hj x h1 h2 => ?_
      have h3 : sA j ≤ lA lv := sA_le_lA (by omega)
      show svMem a.sbP rr (WRelR5.wrX m mL 0 p.xout 0 p.nX) 990 (p.xout + x - 0) = mL x
      rw [Nat.sub_zero]; exact hcell' x (by omega)
    · refine WRelR7.arr_congr _ _ _ _ fun y h1 h2 => ?_
      show svMem a.sbP rr (WRelR5.wrX m mL 0 p.xout 0 p.nX) 990 (p.xout + y - 0) = mL y
      rw [Nat.sub_zero]; exact hcell' y (by omega)
end img
section rwg
variable {w : ℕ} (I : Inst.IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ) (hC : AccC)
noncomputable def RWg (hR : RHy I nT n2 m₁ m₂) :
    Contr.RCon (withR (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR) (mkI I nT n2 m₁ m₂ hC).toR m₁ m₂ :=
  { rcon hC hR with }
end rwg
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable abbrev RJ : Contr.RCon (aJ hX hC h) (pJ hX hC h) (mS lam) (mS lam) :=
  rcon hC (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam))
noncomputable def RW : Contr.RCon (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (mS lam) (mS lam) :=
  RWg (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
    (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam))
end inst
section gen
variable {w : ℕ} (I : Inst.IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ) (hC : AccC)
theorem zone_lt_gen (j : ℕ) :
    aQb I nT n2 m₁ m₂ + qS I nT (n2 + m₁ + m₂) ≤ (mkI I nT n2 m₁ m₂ hC).cOff j := by
  rw [← zone_end I nT n2 m₁ m₂ hC]
  exact (mkI I nT n2 m₁ m₂ hC).cOff_ge j
theorem cA_hi (hR : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ g ∈ (mkI I nT n2 m₁ m₂ hC).toR.cA c, ∀ i, g.addr i < aWb I n2 m₁ m₂ := by
  intro g hg i
  have hx := hR.hxn
  have hn : (vAI I nT n2 m₁ m₂ c).length + 1 ≤ nV I (n2 + m₁ + m₂) := n1_le I nT n2 m₁ m₂ c
  rcases List.mem_append.1 hg with hg | hg
  · rcases CircAS.addr_cA2s _ _ _ _ _ _ _ _ g hg i with h1 | ⟨b, hb, h1⟩
    · simp only [aWb, aD1, aW1, aD2] at h1 ⊢; omega
    · have := (vAI_bound I nT n2 m₁ m₂ c b hb).2
      simp only [aWb, aD1, aW1, aD2]; omega
  · rcases CircA1.addr_cA1c _ _ _ _ g hg i with h1 | h1 | ⟨b, hb, h1⟩
    · simp only [aWb, aD1, aW1, aD2] at h1 ⊢; omega
    · simp only [aWb, aD1, aW1, aD2] at h1 ⊢; omega
    · have := vAI_bound I nT n2 m₁ m₂ c b hb
      simp only [aWb, aD1, aW1, aD2]; omega
theorem frA_gen (hR : RHy I nT n2 m₁ m₂) (c : ℕ) (t : OblivCircuit.Circuit.Tape ((mkI I nT n2 m₁ m₂ hC).toR.cA c))
    (m : Mem w) (y : ℕ) (hy : aQb I nT n2 m₁ m₂ ≤ y) :
    OblivCircuit.Circuit.run ((mkI I nT n2 m₁ m₂ hC).toR.cA c) t m y = m y := by
  refine (PRun.run_frame (fun a => aQb I nT n2 m₁ m₂ ≤ a) _ (fun g hg i hi => ?_) t m m (fun _ _ => rfl)).2 y hy
  have h1 := cA_hi I nT n2 m₁ m₂ hC hR c g hg i
  have : aWb I n2 m₁ m₂ ≤ aQb I nT n2 m₁ m₂ := by unfold aQb; omega
  omega
theorem lev_out_gen (j y : ℕ) (hy : (mkI I nT n2 m₁ m₂ hC).cOff j ≤ y) :
    (y < (mkI I nT n2 m₁ m₂ hC).toR.xout ∨ (mkI I nT n2 m₁ m₂ hC).toR.xout + (mkI I nT n2 m₁ m₂ hC).toR.nX ≤ y) ∧
      (y < (mkI I nT n2 m₁ m₂ hC).toA.sbP ∨ (mkI I nT n2 m₁ m₂ hC).toA.sbP + 990 ≤ y) ∧
      aQb I nT n2 m₁ m₂ ≤ y := by
  have hz := zone_lt_gen I nT n2 m₁ m₂ hC j
  have e1 : (mkI I nT n2 m₁ m₂ hC).toR.xout = I.zb := rfl
  have e2 : (mkI I nT n2 m₁ m₂ hC).toR.nX = I.nX := rfl
  have e3 : (mkI I nT n2 m₁ m₂ hC).toA.sbP = I.SpP := rfl
  have e4 : I.zb = I.SpP + 990 := rfl
  rw [e1, e2, e3]
  simp only [aQb, aWb, aD1, aW1, aD2] at hz ⊢
  omega
theorem hImg_gen (hR : RHy I nT n2 m₁ m₂) (T : ℕ) (L : List Trace)
    (ip : ℕ → ℕ) (c : ℕ) :
    ∀ (mL : Mem w) (V : List (Dict.Ent w)) (rr : Regs w 1021) (m : Mem w),
      Dict.Rep mL (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).lv ((bpG (mkI I nT n2 m₁ m₂ hC) T L ip).cDf c + 1)
        (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).bB ((bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c)
        (V ++ Dict.arr mL (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).bB ((bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c)) →
      (∀ e ∈ V, Access.tagSt (e 1) = 0) →
      Dict.arr (CCall.svMem (withR (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR).sbP rr
          (WRelR5.wrX m mL (mkI I nT n2 m₁ m₂ hC).toR.xa0 (mkI I nT n2 m₁ m₂ hC).toR.xout 0
            (mkI I nT n2 m₁ m₂ hC).toR.nX) 990)
          ((mkI I nT n2 m₁ m₂ hC).toR.xout + (RWg I nT n2 m₁ m₂ hC hR).xB) ((RWg I nT n2 m₁ m₂ hC hR).nEo (c + 1)) =
        Dict.arr mL (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).bB ((bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c) ∧
      ∀ k, (Contr.vImg (withR (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR) (mkI I nT n2 m₁ m₂ hC).toR
          (RWg I nT n2 m₁ m₂ hC hR) (c + 1)
          (CCall.svMem (withR (mkI I nT n2 m₁ m₂ hC).toA (mkI I nT n2 m₁ m₂ hC).toR).sbP rr
            (WRelR5.wrX m mL (mkI I nT n2 m₁ m₂ hC).toR.xa0 (mkI I nT n2 m₁ m₂ hC).toR.xout 0
              (mkI I nT n2 m₁ m₂ hC).toR.nX) 990)).find? (Dict.fk k) =
        (V ++ Dict.arr mL (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).bB
          ((bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c)).find? (Dict.fk k) := by
  intro mL V rr m hRp _
  have hnEo : (RWg I nT n2 m₁ m₂ hC hR).nEo (c + 1) = (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c := by
    show nEs (due I.P0) (fun _ => n2 + m₁ + m₂) (c + 1 - 1) = nEs (due I.P0) (fun _ => n2 + m₁ + m₂) c
    rfl
  have hx := hR.hxn
  have hle : (bpG (mkI I nT n2 m₁ m₂ hC) T L ip).nEf c ≤ n2 + m₁ + m₂ := by
    rw [← hnEo]; exact RInst.nEs_le _ _ c
  refine img_gen _ _ (RWg I nT n2 m₁ m₂ hC hR) (c + 1) _ _ _ _ rfl rfl rfl hnEo rfl (le_of_eq rfl) ?_
    (lA_bB I) mL V rr m hRp
  show I.bB + 3 * _ ≤ I.nX
  omega
end gen
section inst2
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
noncomputable def Cbx (l : ℕ) : ℝ :=
  2 ^ 1140 * (nTv N lam l : ℝ) * (1 + (Nat.clog 2 (nTv N lam l) : ℝ) / (Nat.log 2 lam : ℝ) ^ 2)
theorem htcX (X : ℕ) (hXw : X < 2 ^ w) :
    OblivHT2.HTCostX (WInst.nW N lam X) (mS lam) (mS lam) (WInst.MW hX h X) (WInst.fW hX h X)
      (Cbx (N := N) (lam := lam) (tgt (KK N lam) X)) ((cCLv (tgt (KK N lam) X) : ℕ) : ℝ)
      (Cbx (N := N) (lam := lam) (tgt (KK N lam) X)) (cSpv N lam (tgt (KK N lam) X)) := by
  have hspec := ((Classical.choose_spec (Classical.choose_spec
    (hX w (nTv N lam (tgt (KK N lam) X)) lam h.hlam (nT_ge h _) (nT_le h _) h.hw))) _ hXw).2.1
  show OblivHT2.HTCostX (nTv N lam (tgt (KK N lam) X)) (mS lam) (mS lam)
    (if X < 2 ^ w then Mlv hX h (tgt (KK N lam) X) X else Headline.WHyb.haltM)
    (fCv hX h (tgt (KK N lam) X)) _ _ _ _
  rw [if_pos hXw]
  have e : ((cCLv (tgt (KK N lam) X) : ℕ) : ℝ) = (2 : ℝ) ^ 1140 := by rw [cCLv, Nat.cast_pow, Nat.cast_ofNat]
  rw [e]
  exact htcost_sp hspec (sp_le (N := N) (lam := lam) _)
theorem hcostE (T : ℕ) (L : List Trace) (hT : T ≤ 2 ^ w) {c : ℕ} (hcT : c < T) (xe : ℕ → Bool) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (withR (aJ hX hC h) (pJ hX hC h)).full c j = true → xe j = true →
      ∃ (Cb Cl Ce : ℝ) (Sp : ℕ),
        OblivHT2.HTCostX (WInst.nW N lam (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j)) (mS lam) (mS lam)
          (WInst.MW hX h (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j))
          (WInst.fW hX h (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j)) Cb Cl Ce Sp ∧
        Ce ≤ ((pJ hX hC h).cCE j : ℝ) ∧ Sp ≤ (withR (aJ hX hC h) (pJ hX hC h)).cSp j := by
  intro j _ hf _
  have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
  have hbt := (fullR_bt (KK N lam) _ j hfR).2.1
  have hXw := WRelR4.bt_lt T c j hT hcT hfR
  have hc := htcX hX h _ hXw
  refine ⟨_, _, _, _, hc, ?_, ?_⟩
  · show Cbx (N := N) (lam := lam) (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)) ≤ (cCBv N lam j : ℝ)
    rw [hbt]; exact cCB_ge N lam j
  · show cSpv N lam (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)) ≤ cSpv N lam j
    rw [hbt]
theorem hAX : ∀ l < (pJ hX hC h).nX, (pJ hX hC h).xa0 + 0 + l < (withR (aJ hX hC h) (pJ hX hC h)).NP := by
  intro l hl
  have e1 : (pJ hX hC h).nX = NPv N lam := rfl
  have e2 : (withR (aJ hX hC h) (pJ hX hC h)).NP = NPv N lam := rfl
  have e3 : (pJ hX hC h).xa0 = 0 := rfl
  rw [e1] at hl; rw [e2, e3]; omega
theorem hfXI (c : ℕ) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (pJ hX hC h).xl (c + 1) j = true →
      ∀ y, (withR (aJ hX hC h) (pJ hX hC h)).csb j ≤ y →
        y < (withR (aJ hX hC h) (pJ hX hC h)).cbase j + (withR (aJ hX hC h) (pJ hX hC h)).cSp j →
      (y < (pJ hX hC h).xout ∨ (pJ hX hC h).xout + (pJ hX hC h).nX ≤ y) ∧
        (y < (withR (aJ hX hC h) (pJ hX hC h)).sbP ∨ (withR (aJ hX hC h) (pJ hX hC h)).sbP + 990 ≤ y) ∧
        ∀ (t : OblivCircuit.Circuit.Tape ((pJ hX hC h).cA (c + 1))) (m : Mem w),
          OblivCircuit.Circuit.run ((pJ hX hC h).cA (c + 1)) t m y = m y := fun j _ _ y hy _ =>
  have H := lev_out_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC j y hy
  ⟨H.1, H.2.1, fun t m => frA_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
    (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)) (c + 1) t m y H.2.2⟩
end inst2
end Headline.WRelR10
end
section
set_option autoImplicit false
namespace Headline.CircBS
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
section blk0
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
theorem cBs_step (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3) :
    ∃ G : ((i : Fin (k + 1)) → Perm (Fin (ns i))) → PMF (Mem w),
      ∀ σs : (i : Fin (k + 1)) → Perm (Fin (ns i)),
        PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) (wB ns bs mem (fun i => y i ∘ σs i)) =
          (PMF.uniformOfFintype (Perm (Fin (ns 0)))).bind fun π => G (Function.update σs 0 π) := by
  obtain ⟨σ, hT, hrest⟩ := rest_law hM hC hR h
  have hw := h.hw
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) h.hS
  obtain ⟨cO, hcO, -, -, hcostO, hlawO⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, -, -, -, -⟩ := mul0_spec (w := w) hM ns h.hS
  obtain ⟨cR, hcR, -, -, -, -⟩ := rd0_spec (w := w) hR nT h.hnT
  rw [hcM, hcR] at hrest
  set x₀ := cat ns (fun i r => nrm (y i r)) with hx₀
  set F : (Fin nT → Rec w 3) → Mem w := PerfORAM.writeRecs (clean ns bs rz W Q tb tSp nT mem) tb with hF
  set R : (Fin (Sz ns) → Rec w 3) → PMF (Fin nT → Rec w 3) := fun x =>
    (PMF.uniformOfFintype cM.Tape).bind fun tm => (PMF.uniformOfFintype cR.Tape).map fun tr =>
      OptShuffle.output cR tr (Exch.cmpT (T := nT) mkR zR σ (nrmA (OptShuffle.output cM tm x))) with hR'
  have hBo : Bo ns ≤ Bq ns nT := (B_le h).1
  have hO0 : bs 0 + 3 * ns 0 ≤ Q ∨ Q + Bo ns ≤ bs 0 := by
    have := h.hrz 0; rcases h.hBQ 0 with h1 | h1 <;> [left; right] <;> omega
  have hD : BDisj ns bs := fun i j hij => by
    have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
  refine ⟨fun σs => (R (x₀ ∘ OptShuffle.multiBlockPerm ns σs)).map F, fun σs => ?_⟩
  unfold cBs
  rw [hcO, RunD_plcA cO _ 3 (ns 0) (Bo ns) (bs 0) Q (by norm_num) hcostO hO0]
  have hrd : readRecs w 3 (ns 0) (bs 0) (wB ns bs mem (fun i => y i ∘ σs i)) = y 0 ∘ σs 0 := by
    funext r c; exact wB_in ns bs mem _ hD 0 r c
  rw [hrd]
  rw [show (fun u => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
      (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem (fun i => y i ∘ σs i))) (bs 0)
        (OptShuffle.output cO u (y 0 ∘ σs 0)))) =
      (fun v => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
        (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem (fun i => y i ∘ σs i))) (bs 0) v)) ∘
        (fun u => OptShuffle.output cO u (y 0 ∘ σs 0)) from rfl, ← PMF.bind_map, hlawO, PMF.bind_map]
  have key : ∀ π : Perm (Fin (ns 0)), PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
      (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem (fun i => y i ∘ σs i))) (bs 0) ((y 0 ∘ σs 0) ∘ π)) =
      (R (x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 (σs 0 * π)))).map F := by
    intro π
    rw [wB_upd h, upd_comp, hrest, clean_wB h, gath_wB h]
    rw [show (cat ns fun i r => nrm ((y i ∘ Function.update σs 0 (σs 0 * π) i) r)) =
      x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 (σs 0 * π)) from
        cat_comp ns (fun i r => nrm (y i r)) _]
    rw [hR', PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun tm => ?_)
    rw [PMF.map_comp]; rfl
  exact (congrArg (PMF.bind _) (funext fun π => key π)).trans
    (mulL_avg (σs 0) (fun π => (R (x₀ ∘ OptShuffle.multiBlockPerm ns (Function.update σs 0 π))).map F))
theorem cBs_blk0 (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3) (σs : (i : Fin (k + 1)) → Perm (Fin (ns i)))
    (hσ : ∀ i, i ≠ 0 → σs i = 1) :
    PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) (wB ns bs mem (fun i => y i ∘ σs i)) =
      PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) (wB ns bs mem y) := by
  obtain ⟨G, hG⟩ := cBs_step hO hM hC hR h mem y
  have e2 : y = fun i => y i ∘ (1 : (i : Fin (k + 1)) → Perm (Fin (ns i))) i := by
    funext i; simp
  have e3 : ∀ π : Perm (Fin (ns 0)), Function.update σs 0 π =
      Function.update (1 : (i : Fin (k + 1)) → Perm (Fin (ns i))) 0 π := by
    intro π; funext i
    by_cases hi : i = 0
    · subst hi; simp only [Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, hσ i hi]; rfl
  rw [hG]
  conv_rhs => rw [e2, hG]
  simp only [e3]
end blk0
end Headline.CircBS
namespace Headline.WMerge
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB Headline.CircBS OblivCircuit OptCompactLib Equiv
variable {w : ℕ}
section blk0
variable (hA : RInst.AccC) {m n0 nT : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 nT ns)
def cons0 (ρ : Perm (Fin n0)) : (i : Fin (m + 1)) → Perm (Fin (nsB n0 ns i)) :=
  Fin.cons (α := fun i => Perm (Fin (nsB n0 ns i))) ρ (fun _ => 1)
theorem cons0_ne (ρ : Perm (Fin n0)) (i : Fin (m + 1)) (hi : i ≠ 0) :
    cons0 (ns := ns) ρ i = 1 := by
  obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 hi
  rfl
theorem yB_blk0 (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w) (ρ : Perm (Fin n0)) :
    yB (d ∘ ⇑ρ) tabs = fun i => yB d tabs i ∘ ⇑(cons0 (ns := ns) ρ i) := by
  funext i
  refine Fin.cases ?_ (fun t => ?_) i
  · rfl
  · rfl
theorem mOut_blk0 (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (ρ : Perm (Fin n0)) :
    (PMF.uniformOfFintype (Circuit.Tape (circ hA L))).map (mOut hA L base (d ∘ ⇑ρ) tabs) =
      (PMF.uniformOfFintype (Circuit.Tape (circ hA L))).map (mOut hA L base d tabs) := by
  classical
  have hy := yB_blk0 d tabs ρ
  have hok : okR nT (yB (d ∘ ⇑ρ) tabs) ↔ okR nT (yB d tabs) := by
    rw [hy]; exact okR_comp nT _ _
  unfold mOut
  by_cases h : okR nT (yB d tabs)
  · have h' : okR nT (yB (d ∘ ⇑ρ) tabs) := hok.2 h
    simp only [if_pos h, if_pos h']
    have := cBs_blk0 hA.orp hA.multi hA.cmp hA.rd L.hL base (yB d tabs) (cons0 ρ) (cons0_ne ρ)
    rw [← hy] at this
    have e3 := congrArg (PMF.map (rdT L.tb nT)) this
    simp only [PerfORAM.RunD, PMF.map_comp] at e3
    exact e3
  · have h' : ¬ okR nT (yB (d ∘ ⇑ρ) tabs) := fun h' => h (hok.1 h')
    simp only [if_neg h, if_neg h']
theorem mOutT_blk0 (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (ρ : Perm (Fin n0)) :
    (PMF.uniformOfFintype (MT hA L)).map (mOutT hA L base (d ∘ ⇑ρ) tabs) =
      (PMF.uniformOfFintype (MT hA L)).map (mOutT hA L base d tabs) := by
  have e1 := PerfORAM.map_uniform_equiv (MT.e hA L) (mOut hA L base (d ∘ ⇑ρ) tabs)
  have e2 := PerfORAM.map_uniform_equiv (MT.e hA L) (mOut hA L base d tabs)
  exact (e1.trans (mOut_blk0 hA L base d tabs ρ)).trans e2.symm
end blk0
end Headline.WMerge
end
section
set_option autoImplicit false
namespace Headline.WRelR11
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.DView Headline.Contr
open Headline.CircB Headline.CircBS OblivCircuit OptCompactLib Equiv Headline.WMerge Headline.WOram
variable {w : ℕ}
def blkOf {k : ℕ} (ns bs : Fin k → ℕ) (mem : Mem w) : (i : Fin k) → Fin (ns i) → Rec w 3 :=
  fun i => readRecs w 3 (ns i) (bs i) mem
theorem wB_self {k : ℕ} (ns bs : Fin k → ℕ) (hD : BDisj ns bs) (mem : Mem w) :
    wB ns bs mem (blkOf ns bs mem) = mem := by
  funext a
  by_cases hb : ∃ i, bs i ≤ a ∧ a < bs i + 3 * ns i
  · obtain ⟨i, h1, h2⟩ := hb
    obtain ⟨r, c, rfl⟩ := PerfORAM.region_cases (s := 3) (n := ns i) (bs i) a ⟨h1, h2⟩
    rw [wB_in ns bs mem _ hD i r c]; rfl
  · refine wB_out ns bs mem _ hD a (fun i => ?_)
    by_cases h1 : bs i ≤ a
    · exact Or.inr (by by_contra h2; exact hb ⟨i, h1, by omega⟩)
    · exact Or.inl (by omega)
theorem upd_one {k : ℕ} {ns : Fin (k + 1) → ℕ} (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3)
    (π : Perm (Fin (ns 0))) :
    Function.update y 0 (y 0 ∘ ⇑π) =
      fun i => y i ∘ ⇑(Function.update (1 : (i : Fin (k + 1)) → Perm (Fin (ns i))) 0 π i) := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp only [Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]; rfl
section rd
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
theorem cBs_rd (h : BSL (w := w) ns bs rz W Q tb tSp nT) :
    ∃ Φ : (Fin (Sz ns) → Rec w 3) → PMF (Fin nT → Elem w),
      ∀ (mem : Mem w) (y : (i : Fin (k + 1)) → Fin (ns i) → Rec w 3),
        (PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) (wB ns bs mem y)).map (rdT tb nT) =
          Φ (cat ns (fun i r => nrm (y i r))) := by
  obtain ⟨σ, -, hrest⟩ := rest_law hM hC hR h
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) h.hS
  obtain ⟨cO, hcO, -, -, hcostO, hlawO⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, -, -, -, -⟩ := mul0_spec (w := w) hM ns h.hS
  obtain ⟨cR, hcR, -, -, -, -⟩ := rd0_spec (w := w) hR nT h.hnT
  rw [hcM, hcR] at hrest
  set R : (Fin (Sz ns) → Rec w 3) → PMF (Fin nT → Rec w 3) := fun x =>
    (PMF.uniformOfFintype cM.Tape).bind fun tm => (PMF.uniformOfFintype cR.Tape).map fun tr =>
      OptShuffle.output cR tr (Exch.cmpT (T := nT) mkR zR σ (nrmA (OptShuffle.output cM tm x))) with hR'
  have hO0 : bs 0 + 3 * ns 0 ≤ Q ∨ Q + Bo ns ≤ bs 0 := by
    have := h.hrz 0; have := (B_le h).1; rcases h.hBQ 0 with h1 | h1 <;> [left; right] <;> omega
  have hD : BDisj ns bs := fun i j hij => by
    have := h.hrz i; have := h.hrz j; rcases h.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
  refine ⟨fun x => (PMF.uniformOfFintype (Perm (Fin (ns 0)))).bind fun π =>
    (R (x ∘ OptShuffle.multiBlockPerm ns
      (Function.update (1 : (i : Fin (k + 1)) → Perm (Fin (ns i))) 0 π))).map fun z j => decElem (z j),
    fun mem y => ?_⟩
  unfold cBs
  rw [hcO, RunD_plcA cO _ 3 (ns 0) (Bo ns) (bs 0) Q (by norm_num) hcostO hO0]
  have hrd : readRecs w 3 (ns 0) (bs 0) (wB ns bs mem y) = y 0 := by
    funext r c; exact wB_in ns bs mem _ hD 0 r c
  rw [hrd]
  rw [show (fun u => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
      (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem y)) (bs 0) (OptShuffle.output cO u (y 0)))) =
      (fun v => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
        (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) (wB ns bs mem y)) (bs 0) v)) ∘
        (fun u => OptShuffle.output cO u (y 0)) from rfl, ← PMF.bind_map, hlawO, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun π => ?_)
  simp only [Function.comp]
  rw [wB_upd h, hrest, clean_wB h, gath_wB h, upd_one y π,
    show (cat ns fun i r => nrm ((y i ∘ ⇑(Function.update (1 : (i : Fin (k + 1)) → Perm (Fin (ns i))) 0 π i)) r)) =
      cat ns (fun i r => nrm (y i r)) ∘ OptShuffle.multiBlockPerm ns
        (Function.update (1 : (i : Fin (k + 1)) → Perm (Fin (ns i))) 0 π) from
      cat_comp ns (fun i r => nrm (y i r)) _]
  rw [hR', PMF.map_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun tm => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext tr
  simp only [Function.comp, rdT_write]
end rd
section view
variable (hO : PerfORAM.ORPStmt) (hM : Shuf.MultiStmt) (hC : PerfORAM.CompactStmt) (hR : Shuf.RDStmt)
  {k : ℕ} {ns bs rz : Fin (k + 1) → ℕ} {W Q tb tSp nT : ℕ}
theorem cBs_view (h : BSL (w := w) ns bs rz W Q tb tSp nT) (mem : Mem w)
    (t : Circuit.Tape (cBs hO hM hC hR ns bs rz W Q tb tSp nT)) :
    view tb tSp (Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem) =
      loadArr (rdT tb nT (Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem)) := by
  have hw := h.hw
  obtain ⟨σc, -, hrest⟩ := rest_law hM hC hR h
  have hn0 : ns 0 < 2 ^ w := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => Nat.zero_le (ns i))
    (Finset.mem_univ 0)) h.hS
  obtain ⟨cO, hcO, -, -, hcostO, -⟩ := orp0_spec (w := w) hO (ns 0) hn0
  obtain ⟨cM, hcM, -, -, -, -⟩ := mul0_spec (w := w) hM ns h.hS
  obtain ⟨cR, hcR, -, -, -, hlawR⟩ := rd0_spec (w := w) hR nT h.hnT
  rw [hcM, hcR] at hrest
  have hBo : Bo ns ≤ Bq ns nT := (B_le h).1
  have hO0 : bs 0 + 3 * ns 0 ≤ Q ∨ Q + Bo ns ≤ bs 0 := by
    have := h.hrz 0; rcases h.hBQ 0 with h1 | h1 <;> [left; right] <;> omega
  have hsup : Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem ∈
      (PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) mem).support := by
    unfold PerfORAM.RunD; rw [PMF.support_map]; exact ⟨t, by simp, rfl⟩
  set out := Circuit.run (cBs hO hM hC hR ns bs rz W Q tb tSp nT) t mem with hout
  clear_value out
  have hlaw : PerfORAM.RunD (cBs hO hM hC hR ns bs rz W Q tb tSp nT) mem =
      (PMF.uniformOfFintype cO.Tape).bind fun u => PerfORAM.RunD (rest hM hC hR ns bs rz W Q tb tSp nT)
        (PerfORAM.writeRecs (Shuf.zW Q (Bo ns) mem) (bs 0)
          (OptShuffle.output cO u (readRecs w 3 (ns 0) (bs 0) mem))) := by
    unfold cBs; rw [hcO, RunD_plcA cO _ 3 (ns 0) (Bo ns) (bs 0) Q (by norm_num) hcostO hO0]
  rw [hlaw, PMF.mem_support_bind_iff] at hsup
  obtain ⟨u, -, hsup⟩ := hsup
  set m' := PerfORAM.writeRecs (Shuf.zW Q (Bo ns) mem) (bs 0)
    (OptShuffle.output cO u (readRecs w 3 (ns 0) (bs 0) mem)) with hm'
  clear_value m'
  rw [hrest, PMF.mem_support_bind_iff] at hsup
  obtain ⟨tm, -, hsup⟩ := hsup
  rw [PMF.support_map] at hsup
  obtain ⟨tr, -, hsup⟩ := hsup
  set y := nrmA (OptShuffle.output cM tm (gath ns bs m')) with hy
  set xc : Fin nT → Rec w 3 := Exch.cmpT mkR zR σc y with hxc
  have hxcz : ∀ i, mkR (xc i) = false → xc i = zR := by
    intro i hi
    simp only [hxc, Exch.cmpT] at hi ⊢
    split_ifs at hi ⊢ with h1
    · simp only [hy, nrmA] at hi ⊢; exact nrm_dummy hw _ (by rw [mkR_nrm hw] at hi ⊢; exact hi)
    · rfl
  obtain ⟨π2, hπ2⟩ := out_perm (fun ω : Exch.Gs mkR xc × cR.Tape => OptShuffle.output cR ω.2 (xc ∘ ω.1.1)) xc
    (hlawR xc hxcz) (⟨1, fun _ _ => rfl⟩, tr)
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hπ2
  beta_reduce at hsup
  rw [hπ2] at hsup
  subst hsup
  have hxe : ∀ j, encElem (decElem (xc j)) = xc j := by
    intro j
    simp only [hxc, Exch.cmpT]
    split_ifs with h1
    · simp only [hy, nrmA]; exact enc_nrm hw _
    · rw [dec_zR hw]; rfl
  rw [rdT_write]
  funext a
  unfold view loadArr
  by_cases ha : a < 3 * nT
  · have hTs := h.hTs
    rw [if_pos (by omega), dif_pos ha]
    have e : tb + a = tb + 3 * (a / 3 : ℕ) + (a % 3 : ℕ) := by omega
    rw [e, PerfORAM.writeRecs_apply_in (s := 3) (n := nT) _ tb (xc ∘ π2) ⟨a / 3, by omega⟩
      ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩]
    simp only [Function.comp_apply]
    exact congrFun (hxe _).symm _
  · rw [dif_neg ha]
    split_ifs with hb
    · rw [PerfORAM.writeRecs_apply_out _ _ _ _ (Or.inr (by omega))]
      unfold clean; rw [if_pos (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
    · rfl
end view
theorem badIn_cst (nT : ℕ) (h2 : 2 ≤ nT) : badIn (cst (w := w) nT) = true := by
  unfold badIn
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  intro hd
  have := hd ⟨0, by omega⟩ ⟨1, by omega⟩ (OblivRAM.Word.zero w) (OblivRAM.Word.zero w) (OblivRAM.Word.zero w) rfl rfl
  simp [Fin.ext_iff] at this
section ctrl
variable (hA : RInst.AccC) {m n0 nT : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 nT ns)
open Classical in
noncomputable def cOut (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w) (mc : Mem w)
    (v : Circuit.Tape (circ hA L)) : Fin nT → Elem w :=
  if okR nT (yB d tabs) then rdT L.tb nT (Circuit.run (circ hA L) v mc) else cst nT
theorem law_ctrl (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (mc : Mem w) (ρ : Perm (Fin n0))
    (hblk : ∀ (i : Fin (m + 1)) (r : Fin (nsB n0 ns i)),
      nrm (readRecs w 3 (nsB n0 ns i) (L.bs i) mc r) = nrm (yB (d ∘ ⇑ρ) tabs i r)) :
    (PMF.uniformOfFintype (MT hA L)).map (mOutT hA L base d tabs) =
      (PMF.uniformOfFintype (Circuit.Tape (circ hA L))).map (cOut hA L d tabs mc) := by
  classical
  by_cases hok : okR nT (yB d tabs)
  · have hok' : okR nT (yB (d ∘ ⇑ρ) tabs) := by rw [yB_blk0]; exact (okR_comp nT _ _).2 hok
    have hD : BDisj (nsB n0 ns) L.bs := fun i j hij => by
      have := L.hL.hrz i; have := L.hL.hrz j
      rcases L.hL.hRD i j hij with h1 | h1 <;> [left; right] <;> omega
    rw [← mOutT_blk0 hA L base d tabs ρ]
    refine (PerfORAM.map_uniform_equiv (MT.e hA L) (mOut hA L base (d ∘ ⇑ρ) tabs)).trans ?_
    obtain ⟨Φ, hΦ⟩ := cBs_rd hA.orp hA.multi hA.cmp hA.rd L.hL
    have e1 : (PMF.uniformOfFintype (Circuit.Tape (circ hA L))).map (mOut hA L base (d ∘ ⇑ρ) tabs) =
        (PerfORAM.RunD (circ hA L) (wB (nsB n0 ns) L.bs base (yB (d ∘ ⇑ρ) tabs))).map (rdT L.tb nT) := by
      unfold PerfORAM.RunD; rw [PMF.map_comp]
      congr 1; funext v; simp only [mOut, if_pos hok', Function.comp]
    have e2 : (PMF.uniformOfFintype (Circuit.Tape (circ hA L))).map (cOut hA L d tabs mc) =
        (PerfORAM.RunD (circ hA L) (wB (nsB n0 ns) L.bs mc (blkOf (nsB n0 ns) L.bs mc))).map (rdT L.tb nT) := by
      rw [wB_self _ _ hD]
      unfold PerfORAM.RunD; rw [PMF.map_comp]
      congr 1; funext v; simp only [cOut, if_pos hok, Function.comp]
    rw [e1, e2]
    unfold circ
    rw [hΦ, hΦ]
    congr 1
    funext j
    simp only [cat, blkOf]
    exact (hblk _ _).symm
  · have h1 : mOutT hA L base d tabs = fun _ => cst nT := by
      funext u; simp only [mOutT, mOut, if_neg hok]
    have h2 : cOut hA L d tabs mc = fun _ => cst nT := by
      funext u; simp only [cOut, if_neg hok]
    rw [h1, h2, map_const', map_const']
end ctrl
section tr
variable (hA : RInst.AccC) {m n0 nT : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 nT ns)
open Classical in
noncomputable def gB (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (cc : Circuit (OblivRAM.Word w)) (mc : Mem w) (v : Circuit.Tape cc) : Fin nT → Elem w :=
  if okR nT (yB d tabs) then rdT L.tb nT (Circuit.run cc v mc) else cst nT
theorem gB_law (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (cc : Circuit (OblivRAM.Word w)) (hcc : cc = circ hA L) (mc : Mem w) :
    (PMF.uniformOfFintype (Circuit.Tape cc)).map (gB L d tabs cc mc) =
      (PMF.uniformOfFintype (Circuit.Tape (circ hA L))).map (cOut hA L d tabs mc) := by
  subst hcc; rfl
theorem view_gB (cc : Circuit (OblivRAM.Word w)) (hcc : cc = circ hA L) (mc : Mem w) (v : Circuit.Tape cc) :
    view L.tb L.tSp (Circuit.run cc v mc) = loadArr (rdT L.tb nT (Circuit.run cc v mc)) := by
  subst hcc
  exact cBs_view hA.orp hA.multi hA.cmp hA.rd L.hL mc v
end tr
section mrg
open Headline.WRelGM Headline.WRelR3 Headline.Access Headline.Rebuild Headline.WSim Headline.WRel
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (Pb : WOL.Pub w) (b : BP)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (hA : RInst.AccC) (c : ℕ) {m n0 : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 (n ((c + 1) / b.P0)) ns)
theorem mrgM_of (eu : mU ((c + 1) / b.P0) → MT hA L) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (hmG : ∀ u, mG ((c + 1) / b.P0) ω.r ω.out u = mOutT hA L base d tabs (eu u))
    (hcB : p.cB (c + 1) = circ hA L) (htb : a.cbase (p.tj (c + 1)) = L.tb) (hsp : a.cSp (p.tj (c + 1)) = L.tSp)
    (h2 : 2 ≤ n ((c + 1) / b.P0)) (mc : Mem w) (u : mU ((c + 1) / b.P0)) (vB : Circuit.Tape (p.cB (c + 1)))
    (heq : mG ((c + 1) / b.P0) ω.r ω.out u = gB L d tabs (p.cB (c + 1)) mc vB) :
    MrgM a p Pb b A n M fu Tl Sim κ mU mν mG c u ω (Circuit.run (p.cB (c + 1)) vB mc) := by
  classical
  by_cases hok : okR (n ((c + 1) / b.P0)) (yB d tabs)
  · right
    rw [heq, htb, hsp, view_gB hA L _ hcB mc vB]
    simp only [gB, if_pos hok]
  · left
    rw [hmG]
    simp only [mOutT, mOut, if_neg hok]
    exact badIn_cst _ h2
theorem mrg_law (eu : mU ((c + 1) / b.P0) → MT hA L) (hν : (mν ((c + 1) / b.P0)).map eu = PMF.uniformOfFintype (MT hA L))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (hmG : ∀ u, mG ((c + 1) / b.P0) ω.r ω.out u = mOutT hA L base d tabs (eu u))
    (hcB : p.cB (c + 1) = circ hA L) (mc : Mem w) (ρ : Perm (Fin n0))
    (hblk : ∀ (i : Fin (m + 1)) (r : Fin (nsB n0 ns i)),
      nrm (readRecs w 3 (nsB n0 ns i) (L.bs i) mc r) = nrm (yB (d ∘ ⇑ρ) tabs i r)) :
    (mν ((c + 1) / b.P0)).map (mG ((c + 1) / b.P0) ω.r ω.out) =
      (PMF.uniformOfFintype (Circuit.Tape (p.cB (c + 1)))).map (gB L d tabs (p.cB (c + 1)) mc) := by
  rw [gB_law hA L d tabs _ hcB mc, ← law_ctrl hA L base d tabs mc ρ hblk, ← hν, PMF.map_comp]
  congr 1; funext u; exact hmG u
end mrg
section pre
open Headline.WRelR6 Headline.WRelR5 Headline.WIdeal Headline.WIdealD Headline.WPre Headline.PRun Headline.PForm Headline.WSeg Headline.Access Headline.Rebuild Headline.WRelR4 Headline.PProc OblivRAMLib.Machine CombX.Wrap Headline.Regmap Headline.PExec Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.WRel Headline.PCorr
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c' : ℕ)
noncomputable def preP (vA : Circuit.Tape (p.cA c')) (vX : (dXc a p O hw fP hlay fE hLw hcCE c' a.L).V) :
    List (PIns (CS w) w) :=
  pA a p c' ++ (pB a p c' vA ++ (dXc a p O hw fP hlay fE hLw hcCE c' a.L).prog vX)
noncomputable def preM (S : ℕ → Trace) (x : CSt w a.NP) (vA : Circuit.Tape (p.cA c'))
    (vX : (dXc a p O hw fP hlay fE hLw hcCE c' a.L).V) : Mem w :=
  match (cstep a.NP a.hNP S ((preP a p O hw fP hlay fE hLw hcCE c' vA vX).map liftH) x).1.2.1 with
  | some z => z.2.1
  | none => fun _ => OblivRAM.Word.zero w
theorem p1020_eq (vA : Circuit.Tape (p.cA c')) (vX : (dXc a p O hw fP hlay fE hLw hcCE c' a.L).V)
    (vB : Circuit.Tape (p.cB c')) :
    p1020 a p O hw fP hlay fE hLw hcCE c' vA vX vB = preP a p O hw fP hlay fE hLw hcCE c' vA vX ++ pD a p c' vB := by
  unfold p1020 preP; simp only [List.append_assoc]
theorem mem_p1020 (S : ℕ → Trace) (x : CSt w a.NP) (vA : Circuit.Tape (p.cA c'))
    (vX : (dXc a p O hw fP hlay fE hLw hcCE c' a.L).V) (vB : Circuit.Tape (p.cB c'))
    (rh' : Regs w 1021) (mh' : Mem w) (t' : Trace) (ds' : DS w) (bh' : Hist w)
    (h : (cstep a.NP a.hNP S ((p1020 a p O hw fP hlay fE hLw hcCE c' vA vX vB).map liftH) x).1.2 =
      (some (rh', mh', t'), ds', bh')) :
    mh' = Circuit.run (p.cB c') vB (preM a p O hw fP hlay fE hLw hcCE c' S x vA vX) := by
  rw [p1020_eq, List.map_append, cstep_append] at h
  unfold preM
  set x' := cstep a.NP a.hNP S ((preP a p O hw fP hlay fE hLw hcCE c' vA vX).map liftH) x with hx'
  clear_value x'
  obtain ⟨⟨hh, o, ds, bh⟩, D, i⟩ := x'
  simp only [cstep, ievl_liftH] at h
  cases o with
  | none =>
    exfalso
    simp only [pD, List.singleton_append, ievl_up, ievl_nil, detU] at h
    cases h
  | some z =>
    obtain ⟨r, mz, t⟩ := z
    rw [ievl_pD] at h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact h.1.2.1.symm
theorem ievl_pre (hL : WRelF.LayL a) (vA : Circuit.Tape (p.cA c'))
    (vX : (dXc a p O hw fP hlay fE hLw hcCE c' a.L).V)
    (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w)
    (D : Fin a.NP → OblivRAM.Word w) (mL : Mem w) (S : ℕ → Trace) (i : ℕ) (hD : ∀ k : Fin a.NP, D k = mL k)
    (hok : Ok c' rh) (hw1 : 1 ≤ w)
    (hA : ∀ l < p.nX, p.xa0 + 0 + l < a.NP)
    (hgk : gokT a.SpP (p.CX c') (gcnt (r10U rh)) ((List.range p.nX).map fun l => S (i + l)) = true)
    (hnX : 0 + p.nX < 2 ^ w)
    (xr r3 : ℕ → Regs w 990) (mem3 : ℕ → Mem w) (te : ℕ → Trace)
    (hX : ∀ j (hj : j < a.L) (hx : p.xl c' j = true),
        (∀ q : Fin (990 + 3), 3 ≤ q.val → xr j q = mh (a.csb j + (q.val - 3))) ∧
        Tape.detRun (cExt a p c' j).M O (fE j) (xtN a p O hw fP hlay fE hLw hcCE c' a.L vX j hj hx)
          (setIn (xr j) OblivHT.extractCmd) (view (a.cbase j) (a.cSp j) mh) = some (r3 j, mem3 j, te j) ∧
        (∀ e ∈ te j, e.2 < a.cSp j) ∧ (te j).length ≤ p.cCE j)
    (hfr : ∀ (r : Regs w 1021) j, j < a.L → p.xl c' j = true → ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j →
        mB a p c' vA r (wrX mh mL p.xa0 p.xout 0 p.nX) y = mh y) :
    ∃ (r2 r7 : Regs w 1021) (ds' : DS w) (bh' : Hist w) (t7 : Trace),
      StX r2 (r10U rh) ∧
      (ievl a.NP a.hNP (preP a p O hw fP hlay fE hLw hcCE c' vA vX) (some (rh, mh, t), ds, bh) D S i).1 =
        (some (r7, mrgN a p c' (mB a p c' vA r2 (wrX mh mL p.xa0 p.xout 0 p.nX)) mem3 a.L, t7), ds', bh') := by
  obtain ⟨r2, ds2, bh2, f1, f2, s2, g2, -, -, c2⟩ := ievl_xl a.NP a.hNP a.baseP a.SpP S (p.CX c') p.xa0 p.xout hw1
    p.nX 0 (r10U rh) mh (t ++ []) ds bh D mL i hD (fun l hl => hA l hl) hgk (pc_r10U rh) hnX
  have eA1 : (ievl a.NP a.hNP (pA a p c') (some (rh, mh, t), ds, bh) D S i).1 =
      (some (r2, wrX mh mL p.xa0 p.xout 0 p.nX, t ++ [] ++ trX a.baseP p.xout 0 p.nX i S), ds2, bh2) := by
    unfold pA; rw [List.singleton_append, ievl_up, detU_some]
    rw [List.range_eq_range']; exact f1
  have hct : ctrOf (rB p c' r2) = c' :=
    (kf_ok (kf_trans (kf_rB p c' r2) (kf_trans (kf_of_stX s2) (kf_r10U rh))) hok).2
  set m0 := mB a p c' vA r2 (wrX mh mL p.xa0 p.xout 0 p.nX) with hm0
  set D1 := (ievl a.NP a.hNP (pA a p c') (some (rh, mh, t), ds, bh) D S i).2.1 with hD1
  obtain ⟨r7, e7, -, -, -⟩ := ievl_dX a p O hw fP hlay fE hLw hcCE c' hL (rB p c' r2) m0
    (t ++ [] ++ trX a.baseP p.xout 0 p.nX i S ++ (svTr a.sbP 990 ++ PerfORAM.EmbedR.circTrace (p.cA c')))
    ds2 bh2 D1 S xr r3 mem3 te (ph_rB p c' r2 (by omega)) (lv_rB p c' r2) hct a.L le_rfl vX
    (i + cntQ (pA a p c') + cntQ (pB a p c' vA)) (fun j hj hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hX j hj hx
      refine ⟨fun q hq => ?_, ?_, h3, h4⟩
      · have := hL.1 j
        rw [h1 q hq, hm0, hfr r2 j hj hx _ (by omega) (by have := q.isLt; omega)]
      · have e : view (a.cbase j) (a.cSp j) m0 = view (a.cbase j) (a.cSp j) mh := by
          funext y; simp only [view]
          split_ifs with hy
          · have := hL.1 j
            rw [hm0, hfr r2 j hj hx _ (by omega) (by omega)]
          · rfl
        rw [e]; exact h2)
  have q1 := ievl_seq a (pA a p c') (pB a p c' vA ++ (dXc a p O hw fP hlay fE hLw hcCE c' a.L).prog vX)
    _ D S i _ D1 eA1 rfl
  have q2 := ievl_seq a (pB a p c' vA) ((dXc a p O hw fP hlay fE hLw hcCE c' a.L).prog vX)
    (some (r2, wrX mh mL p.xa0 p.xout 0 p.nX, t ++ [] ++ trX a.baseP p.xout 0 p.nX i S), ds2, bh2)
    D1 S (i + cntQ (pA a p c'))
    (some (rB p c' r2, m0, t ++ [] ++ trX a.baseP p.xout 0 p.nX i S ++
      (svTr a.sbP 990 ++ PerfORAM.EmbedR.circTrace (p.cA c'))), ds2, bh2) D1 (by rw [ievl_pB]) (by rw [ievl_pB])
  refine ⟨r2, r7, ds2, bh2, t ++ [] ++ trX a.baseP p.xout 0 p.nX i S ++
    (svTr a.sbP 990 ++ PerfORAM.EmbedR.circTrace (p.cA c')) ++ trN a p c' te a.L, s2, ?_⟩
  unfold preP
  rw [q1.1, q2.1, e7]
theorem preM_eq (hL : WRelF.LayL a) (vA : Circuit.Tape (p.cA c'))
    (vX : (dXc a p O hw fP hlay fE hLw hcCE c' a.L).V) (hh0 : Hist w)
    (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w)
    (D : Fin a.NP → OblivRAM.Word w) (mL : Mem w) (S : ℕ → Trace) (i : ℕ) (hD : ∀ k : Fin a.NP, D k = mL k)
    (hok : Ok c' rh) (hw1 : 1 ≤ w)
    (hA : ∀ l < p.nX, p.xa0 + 0 + l < a.NP)
    (hgk : gokT a.SpP (p.CX c') (gcnt (r10U rh)) ((List.range p.nX).map fun l => S (i + l)) = true)
    (hnX : 0 + p.nX < 2 ^ w)
    (xr r3 : ℕ → Regs w 990) (mem3 : ℕ → Mem w) (te : ℕ → Trace)
    (hX : ∀ j (hj : j < a.L) (hx : p.xl c' j = true),
        (∀ q : Fin (990 + 3), 3 ≤ q.val → xr j q = mh (a.csb j + (q.val - 3))) ∧
        Tape.detRun (cExt a p c' j).M O (fE j) (xtN a p O hw fP hlay fE hLw hcCE c' a.L vX j hj hx)
          (setIn (xr j) OblivHT.extractCmd) (view (a.cbase j) (a.cSp j) mh) = some (r3 j, mem3 j, te j) ∧
        (∀ e ∈ te j, e.2 < a.cSp j) ∧ (te j).length ≤ p.cCE j)
    (hfr : ∀ (r : Regs w 1021) j, j < a.L → p.xl c' j = true → ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j →
        mB a p c' vA r (wrX mh mL p.xa0 p.xout 0 p.nX) y = mh y) :
    ∃ r2 : Regs w 1021, StX r2 (r10U rh) ∧
      preM a p O hw fP hlay fE hLw hcCE c' S ((hh0, (some (rh, mh, t), ds, bh)), D, i) vA vX =
        mrgN a p c' (mB a p c' vA r2 (wrX mh mL p.xa0 p.xout 0 p.nX)) mem3 a.L := by
  obtain ⟨r2, r7, ds', bh', t7, s2, e⟩ := ievl_pre a p O hw fP hlay fE hLw hcCE c' hL vA vX rh mh t ds bh D mL S i
    hD hok hw1 hA hgk hnX xr r3 mem3 te hX hfr
  refine ⟨r2, s2, ?_⟩
  unfold preM
  simp only [cstep, ievl_liftH]
  rw [e]
theorem mrgN_reg (hL : WRelF.LayL a) (m0 : Mem w) (mem3 : ℕ → Mem w) (j : ℕ) (hx : p.xl c' j = true) (y : ℕ)
    (h1 : a.cbase j ≤ y) (h2 : y < a.cbase j + a.cSp j) :
    ∀ k, j < k → mrgN a p c' m0 mem3 k y = mem3 j (y - a.cbase j)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    simp only [mrgN]
    by_cases hkj : k = j
    · subst hkj; rw [if_pos hx]; simp only [merge]; rw [if_pos ⟨h1, h2⟩]
    · have ih := mrgN_reg hL m0 mem3 j hx y h1 h2 k (by omega)
      split_ifs
      · simp only [merge]
        have := hL.2 j k (Ne.symm hkj) y (by have := hL.1 j; omega) h2
        have := hL.1 k
        rw [if_neg (by omega)]; exact ih
      · exact ih
theorem readArrAt_mrgN (m0 : Mem w) (mem3 : ℕ → Mem w) (B n : ℕ)
    (hd : ∀ j < a.L, p.xl c' j = true → B + 3 * n ≤ a.cbase j ∨ a.cbase j + a.cSp j ≤ B) :
    readArrAt B n (mrgN a p c' m0 mem3 a.L) = readArrAt B n m0 := by
  funext r
  simp only [readArrAt]
  congr 1; funext q
  have hr := r.2; have hq := q.2
  exact mrgN_out a p c' m0 mem3 _ a.L (fun j hj hx => by rcases hd j hj hx with h | h <;> [left; right] <;> omega)
end pre
section blk
theorem nrm_reg (hw1 : 1 ≤ w) (n B : ℕ) (mc mem3 : Mem w)
    (hreg : ∀ (r : Fin n) (c : Fin 3), mc (B + 3 * r + c) = mem3 (3 * r + c)) (o : Fin n → Elem w)
    (ho : ∀ r, o r = readArr n mem3 r) (r : Fin n) :
    nrm (readRecs w 3 n B mc r) = nrm (encElem (o r)) := by
  have e : readRecs w 3 n B mc r = fun c : Fin 3 => mem3 (3 * r + c) := by
    funext c; exact hreg r c
  rw [e, ho r]
  show nrm _ = encElem (decElem (encElem (decElem fun c : Fin 3 => mem3 (3 * ↑r + ↑c))))
  rw [CircA1.decElem_encElem' hw1]
  rfl
theorem hblk_of {m n0 nT : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 nT ns) (mc : Mem w)
    (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w) (ρ : Perm (Fin n0))
    (h0 : ∀ r : Fin n0, nrm (readRecs w 3 n0 (L.bs 0) mc r) = nrm (encElem (d (ρ r))))
    (hs : ∀ (t : Fin m) (r : Fin (ns t)), nrm (readRecs w 3 (ns t) (L.bs t.succ) mc r) = nrm (encElem (tabs t r))) :
    ∀ (i : Fin (m + 1)) (r : Fin (nsB n0 ns i)),
      nrm (readRecs w 3 (nsB n0 ns i) (L.bs i) mc r) = nrm (yB (d ∘ ⇑ρ) tabs i r) := by
  intro i
  induction i using Fin.cases with
  | zero => exact fun r => h0 r
  | succ t => exact fun r => hs t r
theorem hs_of (hw1 : 1 ≤ w) (n nX B : ℕ) (mc mem3 : Mem w) (o : ℕ → Elem w)
    (hout : o = WOram.extA (readArr nX mem3)) (hn : n ≤ nX)
    (hreg : ∀ y, B ≤ y → y < B + 3 * n → mc y = mem3 (y - B)) (r : Fin n) :
    nrm (readRecs w 3 n B mc r) = nrm (encElem (o r)) := by
  refine nrm_reg hw1 n B mc mem3 (fun r c => ?_) (fun q : Fin n => o q) (fun q => ?_) r
  · have hr := r.2; have hc := c.2
    rw [hreg _ (by omega) (by omega)]
    congr 1; omega
  · subst hout
    simp only [WOram.extA, dif_pos (lt_of_lt_of_le q.2 hn)]
    rfl
end blk
section hmrg
open Headline.WRelGM Headline.WRelR3 Headline.WRelR6 Headline.Access Headline.Rebuild Headline.WSim Headline.WRel Headline.WSeg Headline.PRun Headline.WIdeal
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
  (hA : RInst.AccC) (c : ℕ) {m n0 : ℕ} {ns : Fin m → ℕ} (L : Lay w m n0 (n ((c + 1) / b.P0)) ns)
theorem hMrg_of (eu : mU ((c + 1) / b.P0) → MT hA L) (ω' : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (base : Mem w) (d : Fin n0 → Elem w) (tabs : (t : Fin m) → Fin (ns t) → Elem w)
    (hmG : ∀ u, mG ((c + 1) / b.P0) ω'.r ω'.out u = mOutT hA L base d tabs (eu u))
    (hcB : p.cB (c + 1) = circ hA L) (htb : a.cbase (p.tj (c + 1)) = L.tb) (hsp : a.cSp (p.tj (c + 1)) = L.tSp)
    (h2 : 2 ≤ n ((c + 1) / b.P0)) (x : CSt w a.NP) (vA : Circuit.Tape (p.cA (c + 1)))
    (vX : (dXc a p O hw fP hlay fE hLw hcCE (c + 1) a.L).V) (vB : Circuit.Tape (p.cB (c + 1)))
    (u : mU ((c + 1) / b.P0))
    (heq : mG ((c + 1) / b.P0) ω'.r ω'.out u = gB L d tabs (p.cB (c + 1))
      (preM a p O hw fP hlay fE hLw hcCE (c + 1) (fun k => b.L.getD k []) x vA vX) vB) :
    ∀ rh' mh' t' ds' bh', (cstep a.NP a.hNP (fun k => b.L.getD k [])
        ((p1020 a p O hw fP hlay fE hLw hcCE (c + 1) vA vX vB).map liftH) x).1.2 =
          (some (rh', mh', t'), ds', bh') →
      MrgM a p Pb b A n M fu Tl Sim κ mU mν mG c u ω' mh' := by
  intro rh' mh' t' ds' bh' hc
  rw [mem_p1020 a p O hw fP hlay fE hLw hcCE (c + 1) _ x vA vX vB rh' mh' t' ds' bh' hc]
  exact mrgM_of a p Pb b A n M fu Tl Sim κ mU mν mG hA c L eu ω' base d tabs hmG hcB htb hsp h2 _ u vB heq
end hmrg
section perm
theorem fk_of {n : ℕ} {I : Fin n → Elem w} (hI : DistinctKeys I) {i : Fin n} {k v : OblivRAM.Word w}
    (h : I i = some (k, v)) : findKey I k = some v :=
  CircA1.findKey_uniq I k i v h (fun j v' hj => hI j i k v' v hj h)
theorem of_fk {n : ℕ} {I : Fin n → Elem w} {k v : OblivRAM.Word w} (hI : DistinctKeys I)
    (h : findKey I k = some v) : ∃ i, I i = some (k, v) := by
  by_cases hx : ∃ i v', I i = some (k, v')
  · obtain ⟨i, v', hi⟩ := hx
    rw [fk_of hI hi] at h
    cases h; exact ⟨i, hi⟩
  · push Not at hx
    rw [CircA1.findKey_none' I k hx] at h
    cases h
theorem perm_of_fk {n : ℕ} (I J : Fin n → Elem w) (hI : DistinctKeys I) (hJ : DistinctKeys J)
    (rI : ∀ i k v, I i = some (k, v) → k.val < 2 ^ w - 1) (rJ : ∀ i k v, J i = some (k, v) → k.val < 2 ^ w - 1)
    (hf : ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 → findKey I k = findKey J k) :
    ∃ ρ : Perm (Fin n), ∀ i, J (ρ i) = I i := by
  classical
  have hIJ : ∀ i : {i : Fin n // (I i).isSome}, ∃ j : {j : Fin n // (J j).isSome}, J j.1 = I i.1 := by
    rintro ⟨i, hi⟩
    obtain ⟨⟨k, v⟩, hkv⟩ := Option.isSome_iff_exists.1 hi
    have h1 := fk_of hI hkv
    rw [hf k (rI i k v hkv)] at h1
    obtain ⟨j, hj⟩ := of_fk hJ h1
    exact ⟨⟨j, by rw [hj]; rfl⟩, hj.trans hkv.symm⟩
  choose f hf1 using hIJ
  have finj : Function.Injective f := by
    intro i i' he
    have e : I i.1 = I i'.1 := by rw [← hf1 i, ← hf1 i', he]
    obtain ⟨⟨k, v⟩, hkv⟩ := Option.isSome_iff_exists.1 i.2
    have hkv' : I i'.1 = some (k, v) := e ▸ hkv
    exact Subtype.ext (hI _ _ k v v hkv hkv')
  have fsurj : Function.Surjective f := by
    rintro ⟨j, hj⟩
    obtain ⟨⟨k, v⟩, hkv⟩ := Option.isSome_iff_exists.1 hj
    have h1 := fk_of hJ hkv
    rw [← hf k (rJ j k v hkv)] at h1
    obtain ⟨i, hi⟩ := of_fk hI h1
    refine ⟨⟨i, by rw [hi]; rfl⟩, Subtype.ext ?_⟩
    have e : J (f ⟨i, by rw [hi]; rfl⟩).1 = some (k, v) := (hf1 _).trans hi
    exact hJ _ _ k v v e hkv
  let e1 : {i : Fin n // (I i).isSome} ≃ {j : Fin n // (J j).isSome} := Equiv.ofBijective f ⟨finj, fsurj⟩
  have hc : Fintype.card {i : Fin n // ¬ (I i).isSome} = Fintype.card {j : Fin n // ¬ (J j).isSome} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr e1]
  let e2 := Fintype.equivOfCardEq hc
  let g : Fin n → Fin n := fun i =>
    if h : (I i).isSome then (e1 ⟨i, h⟩).1 else (e2 ⟨i, h⟩).1
  have hg : ∀ i, J (g i) = I i := by
    intro i
    by_cases hi : (I i).isSome
    · simp only [g, dif_pos hi]; exact hf1 ⟨i, hi⟩
    · simp only [g, dif_neg hi]
      have h1 := (e2 ⟨i, hi⟩).2
      simp only [Option.not_isSome_iff_eq_none] at h1 hi
      rw [h1, hi]
  have ginj : Function.Injective g := by
    intro i i' he
    by_cases hi : (I i).isSome <;> by_cases hi' : (I i').isSome
    · simp only [g, dif_pos hi, dif_pos hi'] at he
      have := e1.injective (Subtype.ext he)
      exact congrArg Subtype.val this
    · exfalso
      simp only [g, dif_pos hi, dif_neg hi'] at he
      have h1 := (e1 ⟨i, hi⟩).2; have h2 := (e2 ⟨i', hi'⟩).2
      rw [he] at h1; exact h2 h1
    · exfalso
      simp only [g, dif_neg hi, dif_pos hi'] at he
      have h1 := (e2 ⟨i, hi⟩).2; have h2 := (e1 ⟨i', hi'⟩).2
      rw [he] at h1; exact h1 h2
    · simp only [g, dif_neg hi, dif_neg hi'] at he
      have := e2.injective (Subtype.ext he)
      exact congrArg Subtype.val this
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj), hg⟩
end perm
section blk0
theorem h0_of (hw1 : 1 ≤ w) (n0 B : ℕ) (mc : Mem w) (d : Fin n0 → Elem w) (ρ : Perm (Fin n0))
    (hd : ∀ r, readArrAt B n0 mc r = d (ρ r)) (r : Fin n0) :
    nrm (readRecs w 3 n0 B mc r) = nrm (encElem (d (ρ r))) := by
  show encElem (decElem (readRecs w 3 n0 B mc r)) = encElem (decElem (encElem (d (ρ r))))
  rw [CircA1.decElem_encElem' hw1, ← hd r]
  rfl
theorem blk0_of (hw1 : 1 ≤ w) (n0 B : ℕ) (mc : Mem w) (d : Fin n0 → Elem w)
    (hdk : DistinctKeys (readArrAt B n0 mc)) (hrl : ∀ i k v, readArrAt B n0 mc i = some (k, v) → k.val < 2 ^ w - 1)
    (dk : DistinctKeys d) (rl : ∀ i k v, d i = some (k, v) → k.val < 2 ^ w - 1)
    (hf : ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 → findKey (readArrAt B n0 mc) k = findKey d k) :
    ∃ ρ : Perm (Fin n0), ∀ r, nrm (readRecs w 3 n0 B mc r) = nrm (encElem (d (ρ r))) := by
  obtain ⟨ρ, hρ⟩ := perm_of_fk _ d hdk dk hrl rl hf
  exact ⟨ρ, h0_of hw1 n0 B mc d ρ (fun r => (hρ r).symm)⟩
open Headline.WOL in
theorem d1A_props (n : ℕ) (V wt : List (Ent w)) (hn : (d1L V wt).length ≤ n) :
    DistinctKeys (d1A n (d1L V wt)) ∧ ∀ i k v, d1A n (d1L V wt) i = some (k, v) → k.val < 2 ^ w - 1 := by
  refine ⟨WIMrg.d1A_dk _ _ (WIMrg.d1L_keys _ _), fun i k v hi => ?_⟩
  obtain ⟨e, he, rfl, -⟩ := (WIMrg.d1A_mem n (d1L V wt) hn k v).1 ⟨i, hi⟩
  unfold d1L at he
  have := (List.mem_filter.1 he).2
  unfold realE at this
  exact of_decide_eq_true this
end blk0
section instF
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.WMerge Headline.WInst Headline.RInst Headline.HBud Headline.WRelI Headline.HSched Headline.HInst
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem cB_layX (X : ℕ) : (pJ hX hC h).cB (X * 2 ^ l0 lam) = circ hC (layX hX hC h X) := by
  show (mkI (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC).toR.cB (X * 2 ^ l0 lam) = _
  rw [cB_eq, tj_eq]
  unfold circ
  rw [← blk_eq]
  rfl
theorem mul_due {c : ℕ} (hd : HSched.due (2 ^ l0 lam) (c + 1) = true) :
    (c + 1) / 2 ^ l0 lam * 2 ^ l0 lam = c + 1 := by
  unfold HSched.due at hd
  simp only [decide_eq_true_eq] at hd
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd.2)
theorem cB_c {c : ℕ} (hd : HSched.due (2 ^ l0 lam) (c + 1) = true) :
    (pJ hX hC h).cB (c + 1) = circ hC (layX hX hC h ((c + 1) / 2 ^ l0 lam)) := by
  have e := cB_layX hX hC h ((c + 1) / 2 ^ l0 lam)
  rw [mul_due hd] at e
  exact e
theorem tb_c (c : ℕ) :
    (Rebuild.withR (aJ hX hC h) (pJ hX hC h)).cbase ((pJ hX hC h).tj (c + 1)) =
      (layX hX hC h ((c + 1) / 2 ^ l0 lam)).tb := rfl
theorem sp_c (c : ℕ) :
    (Rebuild.withR (aJ hX hC h) (pJ hX hC h)).cSp ((pJ hX hC h).tj (c + 1)) =
      (layX hX hC h ((c + 1) / 2 ^ l0 lam)).tSp := rfl
include h in
theorem nW_two (X : ℕ) : 2 ≤ nW N lam X := by
  unfold nW nTv
  have h1 := N_gt h
  have h2 : 2 ≤ 2 ^ (l0 lam + 1 + tgt (KK N lam) X) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ≤ 2 ^ (LL N - 1) + 1 := by have := Nat.one_le_two_pow (n := LL N - 1); omega
  omega
theorem mGW_wol {m₁ m₂ : ℕ} (Pb : WOL.Pub w) {NL : ℕ} (A : OblivRAM.Adversary w NL) (X : ℕ)
    (r : (WOL.wol Pb A (n1W hX hC h) : OL w m₁ m₂ (n1W hX hC h)).R) (out : ℕ → ℕ → Elem w) (u : MT hC (layX hX hC h X)) :
    mGW hX hC h (WOL.wol Pb A (n1W hX hC h)) X r out u =
      mOutT hC (layX hX hC h X) (fun _ => OblivRAM.Word.zero w) (WOL.d1A (n1W hX hC h X) (WOL.d1L r.V r.wt))
        (tabsOf (nW N lam) (srcW hX hC h X) out) u := rfl
end inst
end instF
end Headline.WRelR11
end
section
set_option autoImplicit false
namespace Headline.WRelR13
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.Access Headline.WOL
variable {w : ℕ}
theorem tagLe_trans (a b c : Ent w) (h1 : tagLe a b = true) (h2 : tagLe b c = true) : tagLe a c = true := by
  unfold tagLe at *
  simp only [decide_eq_true_eq] at *
  omega
theorem tagLe_total (a b : Ent w) : (tagLe a b || tagLe b a) = true := by
  unfold tagLe
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega
theorem first_sorted (l : List (Ent w)) (k : ℕ) (e : Ent w)
    (h : (l.mergeSort tagLe).find? (fk k) = some e) :
    e ∈ l ∧ key e = k ∧ ∀ e' ∈ l, key e' = k → (e 1).val ≤ (e' 1).val := by
  have hs := List.pairwise_mergeSort tagLe_trans tagLe_total l
  obtain ⟨hp, as, bs, he, has⟩ := List.find?_eq_some_iff_append.1 h
  have hk : key e = k := by unfold fk at hp; simpa using hp
  have hem : e ∈ l.mergeSort tagLe := by rw [he]; simp
  refine ⟨(List.mergeSort_perm l tagLe).mem_iff.1 hem, hk, fun e' he' hk' => ?_⟩
  have he'm : e' ∈ l.mergeSort tagLe := (List.mergeSort_perm l tagLe).mem_iff.2 he'
  rw [he] at hs he'm
  rcases List.mem_append.1 he'm with h1 | h1
  · have := has e' h1
    unfold fk at this; simp [hk'] at this
  · rcases List.mem_cons.1 h1 with h2 | h2
    · rw [h2]
    · have hp2 := (List.pairwise_append.1 hs).2.1
      have := (List.pairwise_cons.1 hp2).1 e' h2
      unfold tagLe at this
      simp only [decide_eq_true_eq] at this
      omega
theorem find_dedup : ∀ (l : List (Ent w)) (k : ℕ), (dedup l).find? (fk k) = l.find? (fk k)
  | [], _ => rfl
  | e :: l, k => by
    simp only [dedup]
    by_cases hk : fk k e = true
    · rw [List.find?_cons_of_pos hk, List.find?_cons_of_pos hk]
    · rw [List.find?_cons_of_neg hk, List.find?_cons_of_neg hk, List.find?_filter, ← find_dedup l k]
      congr 1
      funext e'
      unfold fk at hk ⊢
      simp only [decide_eq_true_eq] at hk ⊢
      by_cases h : key e' = k
      · have : k ≠ key e := fun h' => hk h'.symm
        simp [h, this]
      · simp [h]
theorem find_realE (l : List (Ent w)) {k : ℕ} (hk : k < 2 ^ w - 1) :
    (l.filter realE).find? (fk k) = l.find? (fk k) := by
  rw [List.find?_filter]
  congr 1
  funext e
  unfold fk realE
  by_cases h : key e = k
  · subst h; simp [hk]
  · simp [h]
theorem find_d1L (V wt : List (Ent w)) {k : ℕ} (hk : k < 2 ^ w - 1) :
    (d1L V wt).find? (fk k) = (V ++ wt.mergeSort tagLe).find? (fk k) := by
  unfold d1L; rw [find_realE _ hk, find_dedup]
section core
variable {m₁ m₂ : ℕ}
def wtL (L : ℕ) (live xe : ℕ → Bool) (St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w))
    (stl : ℕ → ℕ → Bool) : List (Ent w) :=
  ((List.range L).filter fun j => live j && xe j).flatMap fun j =>
    (lvE j (St j).1 (St j).2).filter fun e => !stl j (key e)
def drpA (keep : ℕ → Bool) (e : Ent w) : Bool :=
  decide (tagSt (e 1) ≠ 0) && (keep (tagLev (e 1)) || staleB (e 1))
theorem mem_lvE {i : ℕ} (hi : 8 * i + 8 ≤ 2 ^ w) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (e : Ent w) :
    e ∈ lvE i S₁ S₂ ↔
      (∃ p k v, S₁ p = some (k, v) ∧ e = tagE (8 * i + 1) k v) ∨
      (∃ p k v, S₂ p = some (k, v) ∧ e = tagE (8 * i + 2) k v) := by
  have := mem_lvM hi (fun _ => false) S₁ S₂ e
  rw [lvM_false] at this
  simpa using this
theorem tagE_val {t : ℕ} (ht : t < 2 ^ w) (k v : Word w) : ((tagE t k v) 1).val = t := val_ofNat ht
theorem ls_of_lvE {L : ℕ} {live : ℕ → Bool} {St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w)}
    {σ : ℕ → ℕ → Bool} {j : ℕ} (hj : j < L) (hl : live j = true) {e : Ent w}
    (he : e ∈ lvE j (St j).1 (St j).2) (hσ : σ j (key e) = false) : LS L live St σ e := by
  refine ⟨j, hj, hl, ?_⟩
  unfold lvM
  refine List.mem_map.2 ⟨e, he, ?_⟩
  unfold mkS; rw [hσ]; rfl
variable (L : ℕ) (live xe keep : ℕ → Bool) (St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w))
  (σ stl : ℕ → ℕ → Bool) (V B : List (Ent w))
theorem d1_match (hL8 : 8 * L ≤ 2 ^ w) (hV : ∀ e ∈ V, tagSt (e 1) = 0) (hB : BOk L live St σ B)
    (hst : ∀ j < L, live j = true → xe j = true → ∀ k, k < 2 ^ w - 1 → (∀ e ∈ V, key e ≠ k) →
      stl j k = σ j k)
    (hKF : ∀ j < L, live j = true → xe j = true → KeyFun (St j).1 ∧ KeyFun (St j).2)
    (hS1 : ∀ j < L, live j = true → xe j = false → keep j = true)
    (hS2 : ∀ j j', j < L → j' < L → live j = true → keep j = true → live j' = true → xe j' = true → j' < j)
    (hS3 : ∀ i j, i < L → j < L → live i = true → live j = true → xe i = true → xe j = true → i < j →
      ∀ k, k < 2 ^ w - 1 → (∀ e ∈ V, key e ≠ k) → σ i k = true → σ j k = true)
    (k : ℕ) (hk : k < 2 ^ w - 1) :
    ((V ++ B).find? (fk k)).bind (fun e => if drpA keep e = true then none else some (e 2)) =
      ((V ++ (wtL L live xe St stl).mergeSort tagLe).find? (fk k)).map (fun e => e 2) := by
  rw [List.find?_append, List.find?_append]
  cases hVf : V.find? (fk k) with
  | some e =>
    have he := hV e (List.mem_of_find?_eq_some hVf)
    simp [drpA, he]
  | none =>
    simp only [Option.none_or]
    have hVk : ∀ e ∈ V, key e ≠ k := by
      intro e he hke
      have := List.find?_eq_none.1 hVf e he
      unfold fk at this; simp [hke] at this
    have hW : ∀ e ∈ wtL L live xe St stl, key e = k →
        ∃ j < L, live j = true ∧ xe j = true ∧ σ j k = false ∧ e ∈ lvE j (St j).1 (St j).2 ∧
          LS L live St σ e := by
      intro e he hke
      simp only [wtL, List.mem_flatMap, List.mem_filter, List.mem_range, Bool.and_eq_true] at he
      obtain ⟨j, ⟨hj, hl, hx⟩, he, hs⟩ := he
      rw [hke] at hs
      have hs' : σ j k = false := by
        rw [← hst j hj hl hx k hk hVk]; simpa using hs
      exact ⟨j, hj, hl, hx, hs', he, ls_of_lvE hj hl he (by rw [hke]; exact hs')⟩
    have hWt : ∀ j < L, ∀ e ∈ lvE j (St j).1 (St j).2, (e 1).val = 8 * j + 1 ∨ (e 1).val = 8 * j + 2 := by
      intro j hj e he
      rcases (mem_lvE (by omega) _ _ e).1 he with ⟨p, k', v, -, rfl⟩ | ⟨p, k', v, -, rfl⟩
      · left; exact tagE_val (by omega) _ _
      · right; exact tagE_val (by omega) _ _
    cases hBf : B.find? (fk k) with
    | none =>
      simp only [Option.bind_none]
      cases hs : (List.mergeSort (wtL L live xe St stl) tagLe).find? (fk k) with
      | none => rfl
      | some e =>
        exfalso
        obtain ⟨hem, hke, -⟩ := first_sorted _ k e hs
        obtain ⟨j, hj, hl, hx, hσ, he, hLS⟩ := hW e hem hke
        have hB' := (hB.memb e (by rw [hke]; exact hk)).2 hLS
        have := List.find?_eq_none.1 hBf e hB'
        unfold fk at this; simp [hke] at this
    | some e =>
      have hkB : key e = k := key_of_find hBf
      have heB := List.mem_of_find?_eq_some hBf
      have hLS := (hB.memb e (by rw [hkB]; exact hk)).1 heB
      have hmin := hB.first k e hBf hk
      obtain ⟨i, hi, hli, htl, hlt, hcase⟩ := ls_tag hL8 hLS
      rw [hkB] at hcase
      have hts : tagSt (e 1) ≠ 0 := by rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
      have hsb : staleB (e 1) = σ i k := by
        unfold staleB
        rcases hcase with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ <;> rw [h2] <;> cases σ i k <;> simp <;> omega
      have hev : 8 * i + 1 ≤ (e 1).val := by
        rcases hcase with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ <;> omega
      simp only [Option.bind_some, drpA, htl, hsb, decide_eq_true hts, Bool.true_and]
      by_cases hkp : keep i = true
      ·
        simp only [hkp, Bool.true_or, if_true]
        cases hs : (List.mergeSort (wtL L live xe St stl) tagLe).find? (fk k) with
        | none => rfl
        | some e' =>
          exfalso
          obtain ⟨hem, hke, -⟩ := first_sorted _ k e' hs
          obtain ⟨j, hj, hl, hx, -, he', hLS'⟩ := hW e' hem hke
          have h1 := hmin e' hLS' hke
          have h2 := hS2 i j hi hj hli hkp hl hx
          rcases hWt j hj e' he' with h3 | h3 <;> omega
      · have hkp' : keep i = false := by simpa using hkp
        have hxi : xe i = true := by
          by_contra hc
          exact hkp (hS1 i hi hli (by simpa using hc))
        simp only [hkp', Bool.false_or]
        cases hσi : σ i k with
        | true =>
          simp only [if_true]
          cases hs : (List.mergeSort (wtL L live xe St stl) tagLe).find? (fk k) with
          | none => rfl
          | some e' =>
            exfalso
            obtain ⟨hem, hke, -⟩ := first_sorted _ k e' hs
            obtain ⟨j, hj, hl, hx, hσj, he', hLS'⟩ := hW e' hem hke
            have h1 := hmin e' hLS' hke
            have hev' : 8 * i + 5 ≤ (e 1).val := by
              rcases hcase with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ <;> rw [h2, hσi] <;> simp
            rcases lt_trichotomy i j with hij | hij | hij
            · have := hS3 i j hi hj hli hl hxi hx hij k hk hVk hσi
              rw [hσj] at this; cases this
            · subst hij; rw [hσj] at hσi; cases hσi
            · rcases hWt j hj e' he' with h3 | h3 <;> omega
        | false =>
          simp only [Bool.false_eq_true, if_false]
          have heL : e ∈ lvE i (St i).1 (St i).2 := by
            obtain ⟨i', hi', hli', hm'⟩ := hLS
            have hii : i' = i := by
              rcases (mem_lvM (by omega) _ _ _ e).1 hm' with ⟨p, k', v, -, rfl⟩ | ⟨p, k', v, -, rfl⟩ <;>
                · unfold tagLev at htl
                  rw [tagE_val (by have := Bool.toNat_le (σ i' k'.val); omega)] at htl
                  have := Bool.toNat_le (σ i' k'.val); omega
            subst hii
            rcases (mem_lvM (by omega) _ _ _ e).1 hm' with ⟨p, k', v, hp, rfl⟩ | ⟨p, k', v, hp, rfl⟩
            · have hk' : k'.val = k := hkB
              rw [hk', hσi] at *
              exact (mem_lvE (by omega) _ _ _).2 (Or.inl ⟨p, k', v, hp, by simp⟩)
            · have hk' : k'.val = k := hkB
              rw [hk', hσi] at *
              exact (mem_lvE (by omega) _ _ _).2 (Or.inr ⟨p, k', v, hp, by simp⟩)
          have hew : e ∈ wtL L live xe St stl := by
            simp only [wtL, List.mem_flatMap, List.mem_filter, List.mem_range, Bool.and_eq_true]
            refine ⟨i, ⟨hi, hli, hxi⟩, heL, ?_⟩
            rw [hkB, hst i hi hli hxi k hk hVk, hσi]; rfl
          cases hs : (List.mergeSort (wtL L live xe St stl) tagLe).find? (fk k) with
          | none =>
            exfalso
            have hm : e ∈ (wtL L live xe St stl).mergeSort tagLe :=
              (List.mergeSort_perm _ tagLe).mem_iff.2 hew
            have := List.find?_eq_none.1 hs e hm
            unfold fk at this; simp [hkB] at this
          | some e' =>
            obtain ⟨hem, hke, hmin'⟩ := first_sorted _ k e' hs
            obtain ⟨j, hj, hl, hx, hσj, he', hLS'⟩ := hW e' hem hke
            have h1 := hmin e' hLS' hke
            have h2 := hmin' e hew hkB
            have heq : (e 1).val = (e' 1).val := le_antisymm h1 h2
            simp only [Option.map_some, Option.some.injEq]
            obtain ⟨hK1, hK2⟩ := hKF i hi hli hxi
            rcases (mem_lvE (by omega) _ _ _).1 heL with ⟨p, k1, v1, hp, rfl⟩ | ⟨p, k1, v1, hp, rfl⟩ <;>
              rcases (mem_lvE (by omega) _ _ _).1 he' with ⟨q, k2, v2, hq, rfl⟩ | ⟨q, k2, v2, hq, rfl⟩ <;>
              rw [tagE_val (by omega), tagE_val (by omega)] at heq
            · have hij : j = i := by omega
              subst hij
              have hkk : k1 = k2 := Fin.ext (hkB.trans hke.symm)
              subst hkk
              exact hK1 p q k1 v1 v2 hp hq
            · omega
            · omega
            · have hij : j = i := by omega
              subst hij
              have hkk : k1 = k2 := Fin.ext (hkB.trans hke.symm)
              subst hkk
              exact hK2 p q k1 v1 v2 hp hq
end core
section arr
theorem findKey_d1A (n : ℕ) (l : List (Ent w)) (hn : l.length ≤ n) (hl : (l.map key).Nodup)
    (k : Word w) : findKey (d1A n l) k = (l.find? (fk k.val)).map (fun e => e 2) := by
  have hdk := WIMrg.d1A_dk n l hl
  cases hf : l.find? (fk k.val) with
  | none =>
    refine CircA1.findKey_none' _ k fun i v hi => ?_
    obtain ⟨e, he, hk, -⟩ := (WIMrg.d1A_mem n l hn k v).1 ⟨i, hi⟩
    have := List.find?_eq_none.1 hf e he
    unfold fk key at this; simp [hk] at this
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hk : key e = k.val := key_of_find hf
    have hk' : e 0 = k := Fin.ext hk
    obtain ⟨i, hi⟩ := (WIMrg.d1A_mem n l hn k (e 2)).2 ⟨e, he, hk', rfl⟩
    exact CircA1.findKey_uniq _ k i (e 2) hi (fun j v' hj => hdk j i k v' (e 2) hj hi)
theorem len_le_of_fk {n : ℕ} (D : Fin n → Elem w) (l : List (Ent w)) (hl : (l.map key).Nodup)
    (hlr : ∀ e ∈ l, key e < 2 ^ w - 1)
    (hf : ∀ k : Word w, k.val < 2 ^ w - 1 → findKey D k = (l.find? (fk k.val)).map (fun e => e 2)) :
    l.length ≤ n := by
  classical
  have hex : ∀ e ∈ l, ∃ i : Fin n, ∃ v, D i = some (e 0, v) := by
    intro e he
    have h1 := hf (e 0) (hlr e he)
    have h2 : (l.find? (fk (e 0).val)).isSome := by
      rw [List.find?_isSome]; exact ⟨e, he, by unfold fk key; simp⟩
    have h3 : (findKey D (e 0)).isSome = true := by rw [h1]; simpa using h2
    obtain ⟨p, v, hp⟩ := (findKey_isSome D (e 0)).1 h3
    exact ⟨p, v, hp⟩
  let f : {e // e ∈ l} → Fin n := fun e => Classical.choose (hex e.1 e.2)
  have hnd : l.Nodup := List.Nodup.of_map key hl
  have hinj : Function.Injective f := by
    rintro ⟨e, he⟩ ⟨e', he'⟩ hee
    have h1 := Classical.choose_spec (hex e he)
    have h2 := Classical.choose_spec (hex e' he')
    simp only [f] at hee
    obtain ⟨v, hv⟩ := h1
    obtain ⟨v', hv'⟩ := h2
    rw [hee] at hv
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq] at hv'
    have hk : key e = key e' := by unfold key; rw [hv'.1]
    exact Subtype.ext ((List.inj_on_of_nodup_map hl) he he' hk)
  have hm : (l.attach.map f).Nodup := (List.nodup_attach.2 hnd).map hinj
  have := hm.length_le_card
  simpa using this
end arr
theorem outN_real {Y : List (Ent w)} {i : ℕ} {k v : Word w} (h : CircA1.outN Y i = some (k, v)) :
    k.val < 2 ^ w - 1 := by
  unfold CircA1.outN at h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]; exact h2.2.2
theorem cA1c_real (A : List ℕ) (W d1 : ℕ) (dr : Ent w → Bool) (hL : CircA1.A1Lay A W d1) (hw : 1 ≤ w)
    {c₁ cc : OblivCircuit.Circuit (Word w)} (he : cc = c₁ ++ CircA1.cA1c A W d1 dr)
    (t : OblivCircuit.Circuit.Tape cc) (m : Mem w) :
    ∀ i k v, readArrAt d1 A.length (OblivCircuit.Circuit.run cc t m) i = some (k, v) → k.val < 2 ^ w - 1 := by
  obtain ⟨t₁, t₂, e⟩ := CircA1.run_split he t m
  rw [e]
  obtain ⟨-, Z, -, -, hO⟩ := CircA1.cA1c_run A W d1 dr hL _ t₂ hw
  rw [hO]
  intro i k v hi
  exact outN_real hi
section sched
open Headline.HSched
theorem xl_of_tgt (K r j : ℕ) (hK : 0 < K) (hf : fullR K r j = true) (ht : j = tgt K (r + 1)) :
    xlR K (r + 1) j = true := by
  simp only [xlR, hf, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  right
  refine ⟨ht, ?_⟩
  by_contra hc
  have hlt : tgt K (r + 1) + 1 < K := by have := tgt_lt hK (r + 1); omega
  have := (HCap.srcs_of_tgt K (r + 1) (by omega) hlt).2
  rw [Nat.add_sub_cancel, ← ht, hf] at this
  cases this
theorem xl_lt_keep (K r j j' : ℕ) (hf : fullR K r j = true) (hx : xlR K (r + 1) j = false)
    (hx' : xlR K (r + 1) j' = true) : j' < j := by
  simp only [xlR, hf, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx
  simp only [xlR, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hx'
  omega
theorem bt_anti (K : ℕ) : ∀ r i j, i < j → fullR K r i = true → fullR K r j = true → bt K r j ≤ bt K r i
  | 0, _, _, _, hi, _ => by simp [fullR] at hi
  | r + 1, i, j, hij, hi, hj => by
    have hsp : ∀ l, bt K (r + 1) l = if tgt K (r + 1) = l then r + 1 else bt K r l := by
      intro l
      unfold bt; rw [Nat.findGreatest_succ]
      by_cases h : tgt K (r + 1) = l
      · rw [if_pos ⟨by omega, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h]
    simp only [fullR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi hj
    rw [hsp i, hsp j]
    rcases hj with ⟨hj1, hj2⟩ | hj2
    · rcases hi with ⟨hi1, hi2⟩ | hi2
      · rw [if_neg (by omega), if_neg (by omega)]
        exact bt_anti K r i j hij hi1 hj1
      · rw [if_neg (by omega), if_pos hi2.symm]
        have := (fullR_bt K r j hj1).2.2
        omega
    · exfalso
      rcases hi with ⟨_, hi2⟩ | hi2 <;> omega
end sched
section gen
open Headline.WRelGM Headline.WRelR3 Headline.WRelR6 Headline.WRelR11 Headline.Rebuild Headline.WSim Headline.WRel Headline.WSeg Headline.PRun Headline.WIdeal Headline.WMark Headline.WSched Headline.WOram Headline.HSched Headline.WMerge OblivCircuit Headline.WRelR5 Headline.CCall Headline.CircB Headline.CircBS OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.WIdealD Headline.WPre Headline.PCorr
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon a p m₁ m₂) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
theorem hblk_goodR (c : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (vA : Circuit.Tape (p.cA (c + 1)))
    (vX : (dXc a p O hw fP hlay fE hLw hcCE (c + 1) a.L).V)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodR a Pb b O A n M fu Tl Sim κ mU mν mG c xe ue ω x)
    (hL : WRelF.LayL a)
    (hxe : ∀ j, xe j = p.xl (c + 1) j)
    (hxf : ∀ j < a.L, p.xl (c + 1) j = true → a.full c j = true)
    (hMe : ∀ j < a.L, p.xl (c + 1) j = true → M (bt b.KL (c / b.P0) j) = (cExt a p (c + 1) j).M)
    (hfue : ∀ j < a.L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j)
    (hvX : ∀ j (hj : j < a.L) (hx : p.xl (c + 1) j = true),
      xtN a p O hw fP hlay fE hLw hcCE (c + 1) a.L vX j hj hx =
        WRelF.tc (hMe j hj hx) (hfue j hj hx) (ue (bt b.KL (c / b.P0) j)))
    (hgE : ∀ j < a.L, p.xl (c + 1) j = true →
      (∀ e ∈ ω.r.pend (bt b.KL (c / b.P0) j), e.2 < a.cSp j) ∧
        (ω.r.pend (bt b.KL (c / b.P0) j)).length ≤ p.cCE j)
    (hA : ∀ l < p.nX, p.xa0 + 0 + l < a.NP) (hnX : p.nX < 2 ^ w)
    (hgk : gokT a.SpP (p.CX (c + 1)) (sumLen b.L (b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c)))
      ((List.range p.nX).map fun l => b.L.getD (b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + l) []) = true)
    (hfX : ∀ j < a.L, p.xl (c + 1) j = true → ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < a.sbP ∨ a.sbP + 990 ≤ y) ∧
      ∀ (t : Circuit.Tape (p.cA (c + 1))) (m : Mem w), Circuit.run (p.cA (c + 1)) t m y = m y)
    (hImg : ∀ (mL : Mem w) (V : List (Ent w)) (rr : Regs w 1021) (m : Mem w),
      Rep mL b.lv (b.cDf c + 1) b.bB (b.nEf c) (V ++ arr mL b.bB (b.nEf c)) → (∀ e ∈ V, tagSt (e 1) = 0) →
      ∀ k, (vImg a p R (c + 1) (svMem a.sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990)).find? (fk k) =
          (V ++ arr mL b.bB (b.nEf c)).find? (fk k))
    (hL8 : 8 * a.L ≤ 2 ^ w)
    (hS1 : ∀ j < a.L, a.full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1))
    (hS2 : ∀ j j', j < a.L → j' < a.L → a.full c j = true → keepL p (c + 1) j →
      a.full c j' = true → p.xl (c + 1) j' = true → j' < j)
    (hbtm : ∀ i j, i < a.L → j < a.L → a.full c i = true → a.full c j = true → i < j →
      bt b.KL (c / b.P0) j ≤ bt b.KL (c / b.P0) i)
    (hlvl : ∀ j < a.L, a.full c j = true → Pb.lvl (bt b.KL (c / b.P0) j) = j)
    (hreal : ∀ (t : Circuit.Tape (p.cA (c + 1))) (m : Mem w) i k v,
      readArrAt R.d1 (R.n1 (c + 1)) (Circuit.run (p.cA (c + 1)) t m) i = some (k, v) → k.val < 2 ^ w - 1)
    (hd1 : ∀ j < a.L, p.xl (c + 1) j = true →
      R.d1 + 3 * R.n1 (c + 1) ≤ a.cbase j ∨ a.cbase j + a.cSp j ≤ R.d1)
    {m n0 nT : ℕ} (src : Fin m → ℕ) (L : Lay w m n0 nT (fun t => n (src t))) (hn0 : R.n1 (c + 1) = n0)
    (hb0 : L.bs 0 = R.d1)
    (hsrc : ∀ t : Fin m, ∃ j < a.L, p.xl (c + 1) j = true ∧ src t = bt b.KL (c / b.P0) j ∧
      L.bs t.succ = a.cbase j ∧ 3 * n (src t) ≤ a.cSp j) :
    ∃ ρ : Equiv.Perm (Fin n0), ∀ (i : Fin (m + 1)) (r : Fin (nsB n0 (fun t => n (src t)) i)),
      nrm (readRecs w 3 (nsB n0 (fun t => n (src t)) i) (L.bs i)
        (preM a p O hw fP hlay fE hLw hcCE (c + 1) (fun k => b.L.getD k []) x vA vX) r) =
      nrm (yB (WOL.d1A n0 (WOL.d1L ω.r.V ω.r.wt) ∘ ⇑ρ) (tabsOf n src ω.out) i r) := by
  subst hn0
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; norm_num at hw)
  obtain ⟨xs, hRc, hRec, hwt⟩ := hG
  obtain ⟨rh, mh, t, ds, bh, hx, hh, hcc, -, hok, hi, hip, hLL, hpg, ht, han, hDV, hS, hlg, -, hVL⟩ := hRc
  obtain ⟨mL, σ, St, hDm, hRep, hVf, hBok, hSt, hMk⟩ := hDV
  obtain ⟨⟨hh0, cs⟩, D, i⟩ := x
  simp only at hx hh hi hpg hDm
  subst hx
  set E := EL a b c a.L xe with hE
  have hEj : ∀ j < a.L, p.xl (c + 1) j = true → E (bt b.KL (c / b.P0) j) := fun j hj hx =>
    ⟨j, hj, hxf j hj hx, by rw [hxe]; exact hx, rfl⟩
  have hex : ∀ j, ∃ (r3 : Regs w 990) (mem3 : Mem w), j < a.L → p.xl (c + 1) j = true →
      Tape.detRun (M (bt b.KL (c / b.P0) j)) O (fu (bt b.KL (c / b.P0) j)) (ue (bt b.KL (c / b.P0) j))
        (setIn (xs (bt b.KL (c / b.P0) j)).r OblivHT.extractCmd) (xs (bt b.KL (c / b.P0) j)).mem =
          some (r3, mem3, ω.r.pend (bt b.KL (c / b.P0) j)) ∧
        ω.out (bt b.KL (c / b.P0) j) = extA (readArr (n (bt b.KL (c / b.P0) j)) mem3) := by
    intro j
    by_cases h : j < a.L ∧ p.xl (c + 1) j = true
    · obtain ⟨⟨-, -, r3, mem3, te, hd, ho, hpe⟩, -⟩ := hRec j h.1 (hxf j h.1 h.2) (by rw [hxe]; exact h.2)
      exact ⟨r3, mem3, fun _ _ => ⟨by rw [hpe]; exact hd, ho⟩⟩
    · exact ⟨fun _ => OblivRAM.Word.zero w, fun _ => OblivRAM.Word.zero w, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose r3 mem3 hd3 using hex
  have hSl : ∀ j (hj : j < a.L) (hx : p.xl (c + 1) j = true),
      (∀ q : Fin (990 + 3), 3 ≤ q.val → (xs (bt b.KL (c / b.P0) j)).r q = mh (a.csb j + (q.val - 3))) ∧
      (xs (bt b.KL (c / b.P0) j)).mem = view (a.cbase j) (a.cSp j) mh := by
    intro j hj hx
    obtain ⟨-, hsg⟩ := hRec j hj (hxf j hj hx) (by rw [hxe]; exact hx)
    obtain ⟨x0, hsl, hxr, hxm, -, -⟩ := hsg rh mh t ds bh rfl
    rw [rst_sl_in E xs ω (hEj j hj hx)] at hsl
    cases hsl
    exact ⟨hxr, hxm⟩
  obtain ⟨r2, -, hpre⟩ := preM_eq a p O hw fP hlay fE hLw hcCE (c + 1) hL vA vX hh0 rh mh t ds bh D mL
    (fun k => b.L.getD k []) i hDm hok hw1 hA
      (gokT_mono _ _ _ (gcnt (r10U rh)) (sumLen b.L i) (by rw [gcnt_r10U]; exact hpg) (by
        rw [show i = b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) from hi.trans hip]; exact hgk))
      (by omega) (fun j => (xs (bt b.KL (c / b.P0) j)).r) r3 mem3 (fun j => ω.r.pend (bt b.KL (c / b.P0) j))
      (fun j hj hx => by
        obtain ⟨h1, h2⟩ := hSl j hj hx
        refine ⟨h1, ?_, (hgE j hj hx).1, (hgE j hj hx).2⟩
        rw [hvX j hj hx, ← WRelF.detRun_tc O (hMe j hj hx) (hfue j hj hx), ← h2]
        exact (hd3 j hj hx).1)
      (fun r j hj hx y h1 h2 => by
        obtain ⟨hx1, hs1, hc1⟩ := hfX j hj hx y h1 h2
        simp only [mB]
        rw [hc1, WRelR6.svMem_out _ _ _ _ hs1, wrX_out _ _ _ _ _ _ hx1])
  rw [hpre]
  set mx := svMem a.sbP (setLx (setPh r2 13) 0) (wrX mh mL p.xa0 p.xout 0 p.nX) 990 with hmx
  set mc := mrgN a p (c + 1) (mB a p (c + 1) vA r2 (wrX mh mL p.xa0 p.xout 0 p.nX)) mem3 a.L with hmc
  have hD1 : readArrAt R.d1 (R.n1 (c + 1)) mc = readArrAt R.d1 (R.n1 (c + 1)) (Circuit.run (p.cA (c + 1)) vA mx) := by
    rw [hmc, readArrAt_mrgN a p (c + 1) _ mem3 R.d1 (R.n1 (c + 1)) hd1]; rfl
  obtain ⟨hdk, hfk⟩ := R.cA_D1 (c + 1) vA mx
  set D1m := readArrAt R.d1 (R.n1 (c + 1)) (Circuit.run (p.cA (c + 1)) vA mx) with hD1m
  set ω₀ := rst E xs ω with hω₀
  have hV0 : ω₀.r.V = ω.r.V := rfl
  have hlg0 : ω₀.r.lg = ω.r.lg := rfl
  have hVf' : ∀ e ∈ ω.r.V, tagSt (e 1) = 0 := hVf
  have hlg' : ∀ q ∈ ω.r.lg, q.1 ≤ c := hlg
  set stl : ℕ → ℕ → Bool := fun j k => WOL.accSince ω.r.lg (bt b.KL (c / b.P0) j * Pb.p0) k with hstl
  have hwtL : ω.r.wt = wtL a.L (a.full c) xe St stl := by
    rw [hwt]
    unfold WE wtL
    refine List.flatMap_congr fun j hj => ?_
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at hj
    obtain ⟨hjL, hf, hx⟩ := hj
    have hxl : p.xl (c + 1) j = true := by rw [← hxe]; exact hx
    have hSj := hSt j hjL hf (xs (bt b.KL (c / b.P0) j)) (rst_sl_in E xs ω (hEj j hjL hxl))
    unfold WOL.freshSt WOL.staleW
    rw [hlvl j hjL hf, hSj]
  have hst : ∀ j < a.L, a.full c j = true → xe j = true → ∀ k, k < 2 ^ w - 1 → (∀ e ∈ ω.r.V, key e ≠ k) →
      stl j k = σ j k := by
    intro j hj hf _ k hk hVk
    have hM := hMk j hj hf k hk
    have hv := hVL k hk
    simp only [hstl, WOL.accSince]
    cases hσ : σ j k with
    | true =>
      obtain ⟨q, hq, h1, -, h3⟩ := hM.1 hσ
      exact List.any_eq_true.2 ⟨q, hq, by simp [h1, h3]⟩
    | false =>
      rw [List.any_eq_false]
      intro q hq hd
      simp only [decide_eq_true_eq] at hd
      by_cases hq1 : q.1 < c / b.P0 * b.P0
      · have := hM.2 ⟨q, hq, hd.1, hq1, hd.2⟩
        rw [hσ] at this; cases this
      · obtain ⟨e, he, hke⟩ := hv.2 ⟨q, hq, by omega, by have := hlg' q hq; omega, hd.2⟩
        exact hVk e he hke
  have hKF : ∀ j < a.L, a.full c j = true → xe j = true → KeyFun (St j).1 ∧ KeyFun (St j).2 := by
    intro j hj hf hx
    have hxl : p.xl (c + 1) j = true := by rw [← hxe]; exact hx
    obtain ⟨⟨-, hbx, -⟩, -⟩ := hRec j hj hf hx
    rw [hSt j hj hf (xs (bt b.KL (c / b.P0) j)) (rst_sl_in E xs ω (hEj j hj hxl))]
    unfold badX at hbx
    simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hbx
    exact ⟨hbx.1.2, hbx.2⟩
  have hfind : ∀ k : OblivRAM.Word w, k.val < 2 ^ w - 1 →
      findKey D1m k = ((WOL.d1L ω.r.V ω.r.wt).find? (fk k.val)).map (fun e => e 2) := by
    intro k hk
    have hI : (vImg a p R (c + 1) mx).find? (fk k.val) = (ω.r.V ++ arr mL b.bB (b.nEf c)).find? (fk k.val) :=
      hImg mL ω.r.V _ _ hRep hVf' k.val
    unfold vImg at hI
    rw [hfk k hk, hI, find_d1L _ _ hk, hwtL]
    refine d1_match a.L (a.full c) xe (fun j => decide (keepL p (c + 1) j)) St σ stl ω.r.V
      (arr mL b.bB (b.nEf c)) hL8 hVf' hBok hst hKF ?_ ?_ ?_ k.val hk
    · intro j hj hf hx
      have hxl : p.xl (c + 1) j = false := by rw [← hxe]; exact hx
      exact decide_eq_true ⟨hxl, hS1 j hj hf hxl⟩
    · intro j j' hj hj' hf hk' hf' hx'
      exact hS2 j j' hj hj' hf (of_decide_eq_true hk') hf' (by rw [← hxe]; exact hx')
    · intro i' j hi' hj hfi hfj _ _ hij k' hk' _ hσ
      have h1 := (hMk i' hi' hfi k' hk').1 hσ
      obtain ⟨q, hq, h2, h3, h4⟩ := h1
      refine (hMk j hj hfj k' hk').2 ⟨q, hq, le_trans ?_ h2, h3, h4⟩
      exact Nat.mul_le_mul_right _ (hbtm i' j hi' hj hfi hfj hij)
  have hlr : ∀ e ∈ WOL.d1L ω.r.V ω.r.wt, key e < 2 ^ w - 1 := by
    intro e he
    unfold WOL.d1L at he
    have := (List.mem_filter.1 he).2
    unfold realE at this
    exact of_decide_eq_true this
  have hlen := len_le_of_fk D1m _ (WIMrg.d1L_keys _ _) hlr hfind
  obtain ⟨dk, rl⟩ := d1A_props (R.n1 (c + 1)) ω.r.V ω.r.wt hlen
  obtain ⟨ρ, hρ⟩ := blk0_of hw1 (R.n1 (c + 1)) R.d1 mc (WOL.d1A (R.n1 (c + 1)) (WOL.d1L ω.r.V ω.r.wt))
    (by rw [hD1]; exact hdk) (by rw [hD1]; exact hreal vA mx) dk rl (fun k hk => by
      rw [hD1, hfind k hk, findKey_d1A _ _ hlen (WIMrg.d1L_keys _ _)])
  refine ⟨ρ, hblk_of L mc _ _ ρ (fun r => by rw [hb0]; exact hρ r) (fun tt r => ?_)⟩
  obtain ⟨j, hj, hxl, hst', hbs, hsp⟩ := hsrc tt
  rw [hbs]
  have ho : ω.out (src tt) = extA (readArr (n (src tt)) (mem3 j)) := by rw [hst']; exact (hd3 j hj hxl).2
  refine hs_of hw1 (n (src tt)) (n (src tt)) (a.cbase j) mc (mem3 j) _ ho le_rfl (fun y h1 h2 => ?_) r
  rw [hmc]
  exact mrgN_reg a p (c + 1) hL _ mem3 j hxl y h1 (by omega) a.L hj
theorem mrgLaw_goodR (hAC : RInst.AccC) (c : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (vA : Circuit.Tape (p.cA (c + 1)))
    (vX : (dXc a p O hw fP hlay fE hLw hcCE (c + 1) a.L).V)
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (hG : GoodR a Pb b O A n M fu Tl Sim κ mU mν mG c xe ue ω x)
    (hL : WRelF.LayL a)
    (hxe : ∀ j, xe j = p.xl (c + 1) j)
    (hxf : ∀ j < a.L, p.xl (c + 1) j = true → a.full c j = true)
    (hMe : ∀ j < a.L, p.xl (c + 1) j = true → M (bt b.KL (c / b.P0) j) = (cExt a p (c + 1) j).M)
    (hfue : ∀ j < a.L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j)
    (hvX : ∀ j (hj : j < a.L) (hx : p.xl (c + 1) j = true),
      xtN a p O hw fP hlay fE hLw hcCE (c + 1) a.L vX j hj hx =
        WRelF.tc (hMe j hj hx) (hfue j hj hx) (ue (bt b.KL (c / b.P0) j)))
    (hgE : ∀ j < a.L, p.xl (c + 1) j = true →
      (∀ e ∈ ω.r.pend (bt b.KL (c / b.P0) j), e.2 < a.cSp j) ∧
        (ω.r.pend (bt b.KL (c / b.P0) j)).length ≤ p.cCE j)
    (hA : ∀ l < p.nX, p.xa0 + 0 + l < a.NP) (hnX : p.nX < 2 ^ w)
    (hgk : gokT a.SpP (p.CX (c + 1)) (sumLen b.L (b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c)))
      ((List.range p.nX).map fun l => b.L.getD (b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + l) []) = true)
    (hfX : ∀ j < a.L, p.xl (c + 1) j = true → ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j →
      (y < p.xout ∨ p.xout + p.nX ≤ y) ∧ (y < a.sbP ∨ a.sbP + 990 ≤ y) ∧
      ∀ (t : Circuit.Tape (p.cA (c + 1))) (m : Mem w), Circuit.run (p.cA (c + 1)) t m y = m y)
    (hImg : ∀ (mL : Mem w) (V : List (Ent w)) (rr : Regs w 1021) (m : Mem w),
      Rep mL b.lv (b.cDf c + 1) b.bB (b.nEf c) (V ++ arr mL b.bB (b.nEf c)) → (∀ e ∈ V, tagSt (e 1) = 0) →
      ∀ k, (vImg a p R (c + 1) (svMem a.sbP rr (wrX m mL p.xa0 p.xout 0 p.nX) 990)).find? (fk k) =
          (V ++ arr mL b.bB (b.nEf c)).find? (fk k))
    (hL8 : 8 * a.L ≤ 2 ^ w)
    (hS1 : ∀ j < a.L, a.full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1))
    (hS2 : ∀ j j', j < a.L → j' < a.L → a.full c j = true → keepL p (c + 1) j →
      a.full c j' = true → p.xl (c + 1) j' = true → j' < j)
    (hbtm : ∀ i j, i < a.L → j < a.L → a.full c i = true → a.full c j = true → i < j →
      bt b.KL (c / b.P0) j ≤ bt b.KL (c / b.P0) i)
    (hlvl : ∀ j < a.L, a.full c j = true → Pb.lvl (bt b.KL (c / b.P0) j) = j)
    (hreal : ∀ (t : Circuit.Tape (p.cA (c + 1))) (m : Mem w) i k v,
      readArrAt R.d1 (R.n1 (c + 1)) (Circuit.run (p.cA (c + 1)) t m) i = some (k, v) → k.val < 2 ^ w - 1)
    (hd1 : ∀ j < a.L, p.xl (c + 1) j = true →
      R.d1 + 3 * R.n1 (c + 1) ≤ a.cbase j ∨ a.cbase j + a.cSp j ≤ R.d1)
    {m n0 : ℕ} (src : Fin m → ℕ) (L : Lay w m n0 (n ((c + 1) / b.P0)) (fun t => n (src t)))
    (hn0 : R.n1 (c + 1) = n0) (hb0 : L.bs 0 = R.d1)
    (hsrc : ∀ t : Fin m, ∃ j < a.L, p.xl (c + 1) j = true ∧ src t = bt b.KL (c / b.P0) j ∧
      L.bs t.succ = a.cbase j ∧ 3 * n (src t) ≤ a.cSp j)
    (eu : mU ((c + 1) / b.P0) → MT hAC L)
    (hν : (mν ((c + 1) / b.P0)).map eu = PMF.uniformOfFintype (MT hAC L))
    (base : Mem w)
    (hmG : ∀ u, mG ((c + 1) / b.P0) (WOL.stC Pb c ω.r) ω.out u =
      mOutT hAC L base (WOL.d1A n0 (WOL.d1L ω.r.V ω.r.wt)) (tabsOf n src ω.out) (eu u))
    (hcB : p.cB (c + 1) = circ hAC L) :
    (mν ((c + 1) / b.P0)).map (mG ((c + 1) / b.P0) (WOL.stC Pb c ω.r) ω.out) =
      (PMF.uniformOfFintype (Circuit.Tape (p.cB (c + 1)))).map
        (gB L (WOL.d1A n0 (WOL.d1L ω.r.V ω.r.wt)) (tabsOf n src ω.out) (p.cB (c + 1))
          (preM a p O hw fP hlay fE hLw hcCE (c + 1) (fun k => b.L.getD k []) x vA vX)) := by
  obtain ⟨ρ, hρ⟩ := hblk_goodR a p R Pb b O A n M fu Tl Sim κ mU mν mG hw fP hlay fE hLw hcCE c xe ue vA vX ω x
    hG hL hxe hxf hMe hfue hvX hgE hA hnX hgk hfX hImg hL8 hS1 hS2 hbtm hlvl hreal hd1 src L hn0 hb0 hsrc
  exact mrg_law (p := p) (b := b) (A := A) (n := n) (M := M) (fu := fu) (Tl := Tl) (Sim := Sim) (κ := κ)
    (mU := mU) (mν := mν) (mG := mG) (Pb := Pb) (hA := hAC) (c := c) (L := L) eu hν
    { ω with r := WOL.stC Pb c ω.r } base _ _ hmG hcB _ ρ hρ
end gen
section genI
open Headline.RInst Headline.Rebuild OblivCircuit
variable (I : Inst.IPar w) (nT : ℕ → ℕ) (n2 m₁ m₂ : ℕ) (hC : AccC)
theorem hreal_gen (hR : RHy I nT n2 m₁ m₂) (c : ℕ) :
    ∀ (t : Circuit.Tape ((mkI I nT n2 m₁ m₂ hC).toR.cA c)) (m : Mem w) i k v,
      readArrAt (aD1 I n2 m₁ m₂) (n1 I nT n2 m₁ m₂ c) (Circuit.run ((mkI I nT n2 m₁ m₂ hC).toR.cA c) t m) i =
        some (k, v) → k.val < 2 ^ w - 1 :=
  fun t m => cA1c_real (vAI I nT n2 m₁ m₂ c) (aW1 I n2 m₁ m₂) (aD1 I n2 m₁ m₂)
    (drpS (mkZ I nT n2 m₁ m₂).toR c) (a1lay (I := I) (nT := nT) (n2 := n2) (m₁ := m₁) (m₂ := m₂) hR c) hR.hw
    rfl t m
theorem hd1_gen (c j : ℕ) :
    aD1 I n2 m₁ m₂ + 3 * n1 I nT n2 m₁ m₂ c ≤ (mkI I nT n2 m₁ m₂ hC).toA.cbase j := by
  have h1 := cbase_ge I nT n2 m₁ m₂ hC j
  have h2 := n1_le I nT n2 m₁ m₂ c
  unfold aQb aWb at h1
  omega
end genI
section inst
open Headline.WInst Headline.RInst Headline.HInst Headline.HBud Headline.WRelI Headline.WRelR10 Headline.WRelR11 Headline.HSched Headline.Rebuild Headline.WRelQ OblivCircuit Headline.WMerge
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem hL8I : 8 * (withR (aJ hX hC h) (pJ hX hC h)).L ≤ 2 ^ w := K_le_N h
theorem hS1I {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (withR (aJ hX hC h) (pJ hX hC h)).full c j = true →
      (pJ hX hC h).xl (c + 1) j = false → j ≠ (pJ hX hC h).tj (c + 1) := by
  intro j _ hf hx hjt
  have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
  have hxR : xlR (KK N lam) ((c + 1) / 2 ^ l0 lam) j = false := hx
  have ht : j = tgt (KK N lam) ((c + 1) / 2 ^ l0 lam) := hjt
  rw [divJ hd] at hxR ht
  rw [xl_of_tgt (KK N lam) _ j (K_pos h) hfR ht] at hxR
  cases hxR
theorem hS2I {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) :
    ∀ j j', j < (withR (aJ hX hC h) (pJ hX hC h)).L → j' < (withR (aJ hX hC h) (pJ hX hC h)).L →
      (withR (aJ hX hC h) (pJ hX hC h)).full c j = true → Contr.keepL (pJ hX hC h) (c + 1) j →
      (withR (aJ hX hC h) (pJ hX hC h)).full c j' = true → (pJ hX hC h).xl (c + 1) j' = true → j' < j := by
  intro j j' _ _ hf hk _ hx'
  have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
  have hxR : xlR (KK N lam) ((c + 1) / 2 ^ l0 lam) j = false := hk.1
  have hxR' : xlR (KK N lam) ((c + 1) / 2 ^ l0 lam) j' = true := hx'
  rw [divJ hd] at hxR hxR'
  exact xl_lt_keep (KK N lam) _ j j' hfR hxR hxR'
theorem hbtmI (T : ℕ) (L : List Trace) (c : ℕ) :
    ∀ i j, i < (withR (aJ hX hC h) (pJ hX hC h)).L → j < (withR (aJ hX hC h) (pJ hX hC h)).L →
      (withR (aJ hX hC h) (pJ hX hC h)).full c i = true → (withR (aJ hX hC h) (pJ hX hC h)).full c j = true →
      i < j → bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j ≤
        bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) i := by
  intro i j _ _ hi hj hij
  show bt (KK N lam) (c / 2 ^ l0 lam) j ≤ bt (KK N lam) (c / 2 ^ l0 lam) i
  exact bt_anti (KK N lam) _ i j hij hi hj
theorem hlvlI (Q : WOL.Pub w) (T : ℕ) (L : List Trace) (c : ℕ) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (withR (aJ hX hC h) (pJ hX hC h)).full c j = true →
      (PbI hX hC h Q).lvl (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j) = j := by
  intro j _ hf
  have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
  show tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j) = j
  exact (fullR_bt (KK N lam) _ j hfR).2.1
theorem hrealI (c : ℕ) :
    ∀ (t : Circuit.Tape ((pJ hX hC h).cA (c + 1))) (m : Mem w) i k v,
      readArrAt (RW hX hC h).d1 ((RW hX hC h).n1 (c + 1)) (Circuit.run ((pJ hX hC h).cA (c + 1)) t m) i =
        some (k, v) → k.val < 2 ^ w - 1 :=
  hreal_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC
    (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)) (c + 1)
theorem hd1I (c : ℕ) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (pJ hX hC h).xl (c + 1) j = true →
      (RW hX hC h).d1 + 3 * (RW hX hC h).n1 (c + 1) ≤ (withR (aJ hX hC h) (pJ hX hC h)).cbase j ∨
        (withR (aJ hX hC h) (pJ hX hC h)).cbase j + (withR (aJ hX hC h) (pJ hX hC h)).cSp j ≤ (RW hX hC h).d1 :=
  fun j _ _ => Or.inl (hd1_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC (c + 1) j)
theorem hn0I {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) :
    (RW hX hC h).n1 (c + 1) = n1W hX hC h ((c + 1) / 2 ^ l0 lam) := by
  show n1 (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) (c + 1) =
    n1 (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) ((c + 1) / 2 ^ l0 lam * 2 ^ l0 lam)
  rw [mul_due hd]
theorem hb0I (X : ℕ) : (layX hX hC h X).bs 0 = (RW hX hC h).d1 := rfl
theorem hsrcLI (T : ℕ) (L : List Trace) {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) :
    ∀ t : Fin (xsW hX hC h ((c + 1) / 2 ^ l0 lam)).length, ∃ j < (withR (aJ hX hC h) (pJ hX hC h)).L,
      (pJ hX hC h).xl (c + 1) j = true ∧
      srcW hX hC h ((c + 1) / 2 ^ l0 lam) t = bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j ∧
      (layX hX hC h ((c + 1) / 2 ^ l0 lam)).bs t.succ = (withR (aJ hX hC h) (pJ hX hC h)).cbase j ∧
      3 * nW N lam (srcW hX hC h ((c + 1) / 2 ^ l0 lam) t) ≤ (withR (aJ hX hC h) (pJ hX hC h)).cSp j := by
  intro t
  have hmem : (xsW hX hC h ((c + 1) / 2 ^ l0 lam)).get t ∈ WNoOv.xs (KK N lam) ((c + 1) / 2 ^ l0 lam) := by
    rw [← xsW_eq]; exact List.get_mem _ _
  obtain ⟨hjK, hxj⟩ := (WNoOv.xs_mem (KK N lam)).1 hmem
  have hX1 : (c + 1) / 2 ^ l0 lam - 1 = c / 2 ^ l0 lam := by rw [divJ hd, Nat.add_sub_cancel]
  refine ⟨(xsW hX hC h ((c + 1) / 2 ^ l0 lam)).get t, hjK, hxj, ?_, rfl, ?_⟩
  · show bt (KK N lam) ((c + 1) / 2 ^ l0 lam - 1) ((xsW hX hC h ((c + 1) / 2 ^ l0 lam)).get t) =
      bt (KK N lam) (c / 2 ^ l0 lam) ((xsW hX hC h ((c + 1) / 2 ^ l0 lam)).get t)
    rw [hX1]
  · have e : nW N lam (srcW hX hC h ((c + 1) / 2 ^ l0 lam) t) =
        nTv N lam ((xsW hX hC h ((c + 1) / 2 ^ l0 lam)).get t) := by
      unfold nW; rw [srcW_tgt]
    rw [e]
    exact (rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)).hT _
end inst
section instLaw
open Headline.WInst Headline.RInst Headline.HInst Headline.HBud Headline.WRelI Headline.WRelR10 Headline.WRelR11 Headline.HSched Headline.Rebuild Headline.WRelQ OblivCircuit Headline.WMerge Headline.WRelGM Headline.WRelR3 Headline.WRelR6 Headline.WRel Headline.WSim Headline.WOram Headline.Dict Headline.Access Headline.CCall Headline.WRelR5 Headline.PRun Headline.WIdeal Headline.WSeg
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (Q : WOL.Pub w) (O : Oracle w) {NL : ℕ} (A : OblivRAM.Adversary w NL) (T : ℕ) (L : List Trace)
  (Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → OblivHT2.StashKernel w (nW N lam i) (mS lam) (mS lam))
  (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, ∀ x,
    (((withR (aJ hX hC h) (pJ hX hC h)).csb j ≤ x ∧ x < (withR (aJ hX hC h) (pJ hX hC h)).csb j + 990) ∨
      ((withR (aJ hX hC h) (pJ hX hC h)).cbase j ≤ x ∧
        x < (withR (aJ hX hC h) (pJ hX hC h)).cbase j + (withR (aJ hX hC h) (pJ hX hC h)).cSp j)) →
    (x < (withR (aJ hX hC h) (pJ hX hC h)).baseP ∨
        (withR (aJ hX hC h) (pJ hX hC h)).baseP + (withR (aJ hX hC h) (pJ hX hC h)).SpP ≤ x) ∧
      (x < (withR (aJ hX hC h) (pJ hX hC h)).sbP ∨ (withR (aJ hX hC h) (pJ hX hC h)).sbP + 960 ≤ x))
  (hLw : (withR (aJ hX hC h) (pJ hX hC h)).L < 2 ^ w)
  (hcCE : ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (pJ hX hC h).cCE j < 2 ^ w * 2 ^ w)
theorem mrgLaw_inst (hT : T ≤ 2 ^ w) {c : ℕ} (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = true)
    (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (WInst.fW hX h i) → Tape.Coin (WInst.MW hX h i))
    (vA : Circuit.Tape ((pJ hX hC h).cA (c + 1)))
    (vX : (dXc (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
      (withR (aJ hX hC h) (pJ hX hC h)).L).V)
    (ω : (WPW (PbI hX hC h Q) A (nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ
      (fun X => MT hC (layX hX hC h X)) (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
      (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h)))).St)
    (x : CSt w (withR (aJ hX hC h) (pJ hX hC h)).NP)
    (hG : GoodR (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L) O A (nW N lam)
      (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ (fun X => MT hC (layX hX hC h X))
      (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
      (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) c xe ue ω x)
    (hxe : ∀ j, xe j = (pJ hX hC h).xl (c + 1) j)
    (hvX : ∀ j (hj : j < (withR (aJ hX hC h) (pJ hX hC h)).L) (hx : (pJ hX hC h).xl (c + 1) j = true),
      xtN (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
          (withR (aJ hX hC h) (pJ hX hC h)).L vX j hj hx =
        WRelF.tc (hMeI hX hC h T L hT hcT hd j hj hx) (hfueI hX hC h T L hd j hj hx)
          (ue (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j)))
    (hgE : ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (pJ hX hC h).xl (c + 1) j = true →
      (∀ e ∈ ω.r.pend (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j),
          e.2 < (withR (aJ hX hC h) (pJ hX hC h)).cSp j) ∧
        (ω.r.pend (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j)).length ≤ (pJ hX hC h).cCE j)
    (hgk : gokT (withR (aJ hX hC h) (pJ hX hC h)).SpP ((pJ hX hC h).CX (c + 1))
      (sumLen (bpI hX hC h T L).L ((bpI hX hC h T L).ipF c + Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pL c) +
        Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pI c)))
      ((List.range (pJ hX hC h).nX).map fun l => (bpI hX hC h T L).L.getD ((bpI hX hC h T L).ipF c +
        Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pL c) + Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pI c) + l) []) =
      true) :
    (PMF.uniformOfFintype (MT hC (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0)))).map
        (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h)) ((c + 1) / (bpI hX hC h T L).P0)
          (WOL.stC (PbI hX hC h Q) c ω.r) ω.out) =
      (PMF.uniformOfFintype (Circuit.Tape ((pJ hX hC h).cB (c + 1)))).map
        (gB (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0))
          (WOL.d1A (n1W hX hC h ((c + 1) / (bpI hX hC h T L).P0)) (WOL.d1L ω.r.V ω.r.wt))
          (tabsOf (nW N lam) (srcW hX hC h ((c + 1) / (bpI hX hC h T L).P0)) ω.out) ((pJ hX hC h).cB (c + 1))
          (preM (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
            (fun k => (bpI hX hC h T L).L.getD k []) x vA vX)) := by
  have hR := rhy hX hC h (budP w N lam) (budP w N lam) (budP w N lam) cCLv (cCBv N lam) (cCBv N lam)
  exact mrgLaw_goodR (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (RW hX hC h) (PbI hX hC h Q)
    (bpI hX hC h T L) O A (nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ
    (fun X => MT hC (layX hX hC h X)) (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
    (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) hw fP hlay (fCv hX h) hLw hcCE hC c xe ue vA vX ω x hG
    (WRelF.inst_layL' (hJ hX hC h) (pJ hX hC h)) hxe (hxfI hX hC h hd) (hMeI hX hC h T L hT hcT hd)
    (hfueI hX hC h T L hd) hvX hgE (hAX hX hC h) ((rhyp_all hX hC h (c + 1)).hnX) hgk (hfXI hX hC h c)
    (fun mL V rr m hRp hV => (hImg_gen (HBud.bI hX hC h) (nTv N lam) (n2v N lam) (mS lam) (mS lam) hC hR T L
      (ipI hX hC h) c mL V rr m hRp hV).2)
    (hL8I hX hC h) (hS1I hX hC h hd) (hS2I hX hC h hd) (hbtmI hX hC h T L c) (hlvlI hX hC h Q T L c)
    (hrealI hX hC h c) (hd1I hX hC h c) (srcW hX hC h ((c + 1) / (bpI hX hC h T L).P0))
    (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0)) (hn0I hX hC h hd) (hb0I hX hC h _) (hsrcLI hX hC h T L hd)
    id (PMF.map_id _) (fun _ => OblivRAM.Word.zero w) (fun u => mGW_wol hX hC h (m₁ := mS lam) (m₂ := mS lam) (PbI hX hC h Q) A _ _ _ u)
    (cB_c hX hC h hd)
set_option maxHeartbeats 2000000 in
theorem hMrg_inst {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true)
    (ω : (WPW (PbI hX hC h Q) A (nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ
      (fun X => MT hC (layX hX hC h X)) (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
      (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h)))).St)
    (x : CSt w (withR (aJ hX hC h) (pJ hX hC h)).NP)
    (vA : Circuit.Tape ((pJ hX hC h).cA (c + 1)))
    (vX : (dXc (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
      (withR (aJ hX hC h) (pJ hX hC h)).L).V)
    (vB : Circuit.Tape ((pJ hX hC h).cB (c + 1)))
    (u : MT hC (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0)))
    (heq : mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h)) ((c + 1) / (bpI hX hC h T L).P0)
          (WOL.stC (PbI hX hC h Q) c ω.r) ω.out u =
      gB (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0))
          (WOL.d1A (n1W hX hC h ((c + 1) / (bpI hX hC h T L).P0)) (WOL.d1L ω.r.V ω.r.wt))
          (tabsOf (nW N lam) (srcW hX hC h ((c + 1) / (bpI hX hC h T L).P0)) ω.out) ((pJ hX hC h).cB (c + 1))
          (preM (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
            (fun k => (bpI hX hC h T L).L.getD k []) x vA vX) vB) :
    ∀ (rh' : Regs w 1021) (mh' : Mem w) (t' : Trace) (ds' : DS w) (bh' : Hist w),
      (cstep (withR (aJ hX hC h) (pJ hX hC h)).NP (withR (aJ hX hC h) (pJ hX hC h)).hNP
        (fun k => (bpI hX hC h T L).L.getD k [])
        ((p1020 (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
          vA vX vB).map liftH) x).1.2 = (some (rh', mh', t'), ds', bh') →
      MrgM (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (PbI hX hC h Q) (bpI hX hC h T L) A (nW N lam)
        (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ (fun X => MT hC (layX hX hC h X))
        (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
        (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) c u
        { ω with r := WOL.stC (PbI hX hC h Q) c ω.r } mh' :=
  hMrg_of (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (PbI hX hC h Q) (bpI hX hC h T L) O A (nW N lam)
    (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ (fun X => MT hC (layX hX hC h X))
    (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
    (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) hw fP hlay (fCv hX h) hLw hcCE hC c
    (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0)) id { ω with r := WOL.stC (PbI hX hC h Q) c ω.r }
    (fun _ => OblivRAM.Word.zero w) _ _ (fun u => mGW_wol hX hC h (m₁ := mS lam) (m₂ := mS lam) (PbI hX hC h Q) A _ _ _ u)
    (cB_c hX hC h hd) (tb_c hX hC h c) (sp_c hX hC h c) (nW_two h _) x vA vX vB u heq
set_option maxHeartbeats 2000000 in
theorem mrgHyp_inst (hT : T ≤ 2 ^ w) {c : ℕ} (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = true)
    (hgk : gokT (withR (aJ hX hC h) (pJ hX hC h)).SpP ((pJ hX hC h).CX (c + 1))
      (sumLen (bpI hX hC h T L).L ((bpI hX hC h T L).ipF c + Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pL c) +
        Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pI c)))
      ((List.range (pJ hX hC h).nX).map fun l => (bpI hX hC h T L).L.getD ((bpI hX hC h T L).ipF c +
        Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pL c) + Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pI c) + l) []) =
      true) :
    ∀ (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (WInst.fW hX h i) → Tape.Coin (WInst.MW hX h i))
      (ω : (WPW (PbI hX hC h Q) A (nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ
        (fun X => MT hC (layX hX hC h X)) (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
        (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h)))).St)
      (x : CSt w (withR (aJ hX hC h) (pJ hX hC h)).NP)
      (vA : OblivCircuit.Circuit.Tape ((pJ hX hC h).cA (c + 1)))
      (vX : (dXc (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
        (withR (aJ hX hC h) (pJ hX hC h)).L).V),
      GoodR (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L) O A (nW N lam)
        (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ (fun X => MT hC (layX hX hC h X))
        (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
        (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) c xe ue ω x →
      (∀ j, xe j = (pJ hX hC h).xl (c + 1) j) →
      (∀ j (hj : j < (withR (aJ hX hC h) (pJ hX hC h)).L) (hx : (pJ hX hC h).xl (c + 1) j = true),
        xtN (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
            (withR (aJ hX hC h) (pJ hX hC h)).L vX j hj hx =
          WRelF.tc (hMeI hX hC h T L hT hcT hd j hj hx) (hfueI hX hC h T L hd j hj hx)
            (ue (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j))) →
      ∃ K : PMF (MT hC (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0)) ×
          OblivCircuit.Circuit.Tape ((pJ hX hC h).cB (c + 1))),
        K.map Prod.fst = PMF.uniformOfFintype (MT hC (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0))) ∧
        K.map Prod.snd = PMF.uniformOfFintype (OblivCircuit.Circuit.Tape ((pJ hX hC h).cB (c + 1))) ∧
        ∀ q ∈ K.support, ∀ (rh' : Regs w 1021) (mh' : Mem w) (t' : Trace) (ds' : DS w) (bh' : Hist w),
          (cstep (withR (aJ hX hC h) (pJ hX hC h)).NP (withR (aJ hX hC h) (pJ hX hC h)).hNP
            (fun k => (bpI hX hC h T L).L.getD k [])
            ((p1020 (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
              vA vX q.2).map liftH) x).1.2 = (some (rh', mh', t'), ds', bh') →
          MrgM (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (PbI hX hC h Q) (bpI hX hC h T L) A (nW N lam)
            (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ (fun X => MT hC (layX hX hC h X))
            (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
            (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) c q.1
            { ω with r := WOL.stC (PbI hX hC h Q) c ω.r } mh' := by
  intro xe ue ω x vA vX hG hxe hvX
  have hgE := fun j (hj : j < (withR (aJ hX hC h) (pJ hX hC h)).L) (hx : (pJ hX hC h).xl (c + 1) j = true) =>
    Headline.WRelR9.hgE_of (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L) O A (nW N lam)
      (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ (fun X => MT hC (layX hX hC h X))
      (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
      (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) c xe ue ω x hG
      (withR (aJ hX hC h) (pJ hX hC h)).cSp (pJ hX hC h).cCE (hcostE hX hC h T L hT hcT xe) j hj
      (hxfI hX hC h hd j hj hx) (by rw [hxe]; exact hx)
  obtain ⟨K, h1, h2, h3⟩ := Headline.WSim.coupling_of_map_eq _ _ _ _
    (mrgLaw_inst hX hC h Q O A T L Tl Sim κ hw fP hlay hLw hcCE hT hcT hd xe ue vA vX ω x hG hxe hvX hgE hgk)
  exact ⟨K, h1, h2, fun q hq => hMrg_inst hX hC h Q O A T L Tl Sim κ hw fP hlay hLw hcCE hd ω x vA vX q.2 q.1
    (h3 q hq)⟩
end instLaw
end Headline.WRelR13
end

-- ===== solution =====
open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.Access
  Headline.WOL
open Headline.WInst Headline.RInst Headline.HInst Headline.HBud Headline.WRelI Headline.WRelR10
  Headline.WRelR11 Headline.HSched Headline.Rebuild Headline.WRelQ OblivCircuit Headline.WMerge
  Headline.WRelGM Headline.WRelR3 Headline.WRelR6 Headline.WRel Headline.WSim Headline.WOram Headline.Dict
  Headline.Access Headline.CCall Headline.WRelR5 Headline.PRun Headline.WIdeal Headline.WSeg
open Headline Headline.WRelR13

variable {w : ℕ}
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (Q : WOL.Pub w) (O : Oracle w) {NL : ℕ} (A : OblivRAM.Adversary w NL) (T : ℕ) (L : List Trace)
  (Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → OblivHT2.StashKernel w (nW N lam i) (mS lam) (mS lam))
  (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, ∀ x,
    (((withR (aJ hX hC h) (pJ hX hC h)).csb j ≤ x ∧ x < (withR (aJ hX hC h) (pJ hX hC h)).csb j + 990) ∨
      ((withR (aJ hX hC h) (pJ hX hC h)).cbase j ≤ x ∧
        x < (withR (aJ hX hC h) (pJ hX hC h)).cbase j + (withR (aJ hX hC h) (pJ hX hC h)).cSp j)) →
    (x < (withR (aJ hX hC h) (pJ hX hC h)).baseP ∨
        (withR (aJ hX hC h) (pJ hX hC h)).baseP + (withR (aJ hX hC h) (pJ hX hC h)).SpP ≤ x) ∧
      (x < (withR (aJ hX hC h) (pJ hX hC h)).sbP ∨ (withR (aJ hX hC h) (pJ hX hC h)).sbP + 960 ≤ x))
  (hLw : (withR (aJ hX hC h) (pJ hX hC h)).L < 2 ^ w)
  (hcCE : ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (pJ hX hC h).cCE j < 2 ^ w * 2 ^ w)

set_option maxHeartbeats 2000000 in
theorem solution (hT : T ≤ 2 ^ w) {c : ℕ} (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = true)
    (hgk : gokT (withR (aJ hX hC h) (pJ hX hC h)).SpP ((pJ hX hC h).CX (c + 1))
      (sumLen (bpI hX hC h T L).L ((bpI hX hC h T L).ipF c + Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pL c) +
        Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pI c)))
      ((List.range (pJ hX hC h).nX).map fun l => (bpI hX hC h T L).L.getD ((bpI hX hC h T L).ipF c +
        Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pL c) + Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pI c) + l) []) =
      true) :
    ∀ (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (WInst.fW hX h i) → Tape.Coin (WInst.MW hX h i))
      (ω : (WPW (PbI hX hC h Q) A (nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ
        (fun X => MT hC (layX hX hC h X)) (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
        (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h)))).St)
      (x : CSt w (withR (aJ hX hC h) (pJ hX hC h)).NP)
      (vA : OblivCircuit.Circuit.Tape ((pJ hX hC h).cA (c + 1)))
      (vX : (dXc (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
        (withR (aJ hX hC h) (pJ hX hC h)).L).V),
      GoodR (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L) O A (nW N lam)
        (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ (fun X => MT hC (layX hX hC h X))
        (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
        (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) c xe ue ω x →
      (∀ j, xe j = (pJ hX hC h).xl (c + 1) j) →
      (∀ j (hj : j < (withR (aJ hX hC h) (pJ hX hC h)).L) (hx : (pJ hX hC h).xl (c + 1) j = true),
        xtN (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
            (withR (aJ hX hC h) (pJ hX hC h)).L vX j hj hx =
          WRelF.tc (hMeI hX hC h T L hT hcT hd j hj hx) (hfueI hX hC h T L hd j hj hx)
            (ue (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j))) →
      ∃ K : PMF (MT hC (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0)) ×
          OblivCircuit.Circuit.Tape ((pJ hX hC h).cB (c + 1))),
        K.map Prod.fst = PMF.uniformOfFintype (MT hC (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0))) ∧
        K.map Prod.snd = PMF.uniformOfFintype (OblivCircuit.Circuit.Tape ((pJ hX hC h).cB (c + 1))) ∧
        ∀ q ∈ K.support, ∀ (rh' : Regs w 1021) (mh' : Mem w) (t' : Trace) (ds' : DS w) (bh' : Hist w),
          (cstep (withR (aJ hX hC h) (pJ hX hC h)).NP (withR (aJ hX hC h) (pJ hX hC h)).hNP
            (fun k => (bpI hX hC h T L).L.getD k [])
            ((p1020 (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
              vA vX q.2).map liftH) x).1.2 = (some (rh', mh', t'), ds', bh') →
          MrgM (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (PbI hX hC h Q) (bpI hX hC h T L) A (nW N lam)
            (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ (fun X => MT hC (layX hX hC h X))
            (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
            (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) c q.1
            { ω with r := WOL.stC (PbI hX hC h Q) c ω.r } mh' :=
  @Headline.WRelR13.mrgHyp_inst w N lam hX hC h Q O NL A T L Tl Sim κ hw fP hlay hLw hcCE hT c hcT hd hgk
