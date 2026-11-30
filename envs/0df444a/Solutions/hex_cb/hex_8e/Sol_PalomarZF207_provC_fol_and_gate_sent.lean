-- Prove2me | solution 1 for PalomarZF207.provC_fol_and_gate_sent
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-29T17:58:44.840666+00:00
-- url     : https://prove2.me/submissions/a116689c-ffca-4610-88d1-219a98151609

import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate

open PalomarZF207 PalomarZF207Calc PalomarZF207ChiGate

/-! ### Section 1: Propositional Completeness & EFQ for Bounded Calculus C (`ProvCB`) -/

private theorem le_Ic_left (a b : Nat) : a ≤ Ic a b := by
  unfold Ic cantor
  have h1 : a ≤ (a + b) * (a + b + 1) / 2 := by
    have h2 : 2 * a ≤ (a + b) * (a + b + 1) := by
      have : a ≤ a + b := Nat.le_add_right a b
      have : 2 * (a + b) ≤ (a + b) * (a + b + 1) := by
        cases h : a + b with
        | zero => simp
        | succ k =>
          have : 2 ≤ k + 2 := by omega
          calc 2 * (k + 1) = (k + 1) * 2 := Nat.mul_comm _ _
            _ ≤ (k + 1) * (k + 2) := Nat.mul_le_mul_left _ this
      omega
    omega
  omega

private theorem le_Ic_right (a b : Nat) : b ≤ Ic a b := by
  unfold Ic cantor; omega

private theorem lt_Ic_of_pos (a b : Nat) (h : 0 < a + b) : a < Ic a b ∧ b < Ic a b := by
  unfold Ic cantor
  have h1 : a + b ≤ (a + b) * (a + b + 1) / 2 := by
    cases hk : a + b with
    | zero => omega
    | succ k =>
      have : 2 ≤ k + 2 := by omega
      have : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by
        calc 2 * (k + 1) = (k + 1) * 2 := Nat.mul_comm _ _
          _ ≤ (k + 1) * (k + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  omega

private theorem lt_Mc (a b : Nat) : a < Mc a b ∧ b < Mc a b := by
  have h1 : a ≤ Ic a b := le_Ic_left a b
  have h2 : b ≤ Ic a b := le_Ic_right a b
  unfold Mc Ic at *
  omega

private theorem ax_A (p q r s : Nat) (h : q ≤ r) :
    ProvCB (Ic (Ic (Ic p q) r) (Ic (Ic r p) (Ic s p))) :=
  ProvCB.ax_rho8 r s p q h

private theorem m2 (p q r : Nat) :
    ProvCB (Ic (Ic (Ic p q) p) (Ic r p)) :=
  (ProvCB.mp (ProvCB.mp (ProvCB.mp (ax_A (Ic (Ic (Ic p q) p) (Ic r p)) (Ic p q) (Ic (Ic p 0) (Ic p q)) 0 (Nat.le_trans (Nat.le_refl _) (le_Ic_right _ _))) (ProvCB.mp (ax_A (Ic p q) (Ic p q) (Ic (Ic (Ic p q) p) (Ic r p)) (Ic p 0) (Nat.le_trans (Nat.le_trans (Nat.le_refl _) (le_Ic_left _ _)) (le_Ic_left _ _))) (ax_A p q (Ic p q) r (Nat.le_trans (Nat.le_refl _) (le_Ic_right _ _))))) (ax_A p 0 (Ic p q) r (Nat.zero_le _))) ProvCB.truth)

private theorem m3 (p q r : Nat) :
    ProvCB (Ic (Ic (Ic p q) r) (Ic q r)) :=
  (ProvCB.mp (ProvCB.mp (ProvCB.mp (ax_A (Ic (Ic (Ic p q) r) (Ic q r)) (Ic p q) (Ic (Ic r 0) (Ic p q)) 0 (Nat.le_trans (Nat.le_refl _) (le_Ic_right _ _))) (ProvCB.mp (ax_A (Ic p q) (Ic q r) (Ic (Ic (Ic p q) r) (Ic q r)) (Ic r 0) (Nat.le_trans (Nat.le_refl _) (le_Ic_right _ _))) (ProvCB.mp (ax_A (Ic q r) q (Ic p q) (Ic (Ic p q) r) (Nat.le_trans (Nat.le_refl _) (le_Ic_right _ _))) (m2 q r p)))) (ax_A r 0 (Ic p q) q (Nat.zero_le _))) ProvCB.truth)

private theorem m4 (p q r : Nat) :
    ProvCB (Ic p (Ic (Ic p q) (Ic r q))) :=
  (ProvCB.mp (m3 (Ic q 0) p (Ic (Ic p q) (Ic r q))) (ax_A q 0 p r (Nat.zero_le _)))

private theorem m5 (p q r s t : Nat) :
    ProvCB (Ic (Ic (Ic p q) (Ic r s)) (Ic (Ic (Ic q t) s) (Ic r s))) :=
  (ProvCB.mp (ProvCB.mp (ProvCB.mp (ax_A (Ic (Ic (Ic p q) (Ic r s)) (Ic (Ic (Ic q t) s) (Ic r s))) (Ic p q) (Ic (Ic (Ic r s) 0) (Ic p q)) 0 (Nat.le_trans (Nat.le_refl _) (le_Ic_right _ _))) (ProvCB.mp (ax_A (Ic p q) (Ic (Ic (Ic q t) s) (Ic r s)) (Ic (Ic (Ic p q) (Ic r s)) (Ic (Ic (Ic q t) s) (Ic r s))) (Ic (Ic r s) 0) (Nat.le_trans (Nat.le_refl _) (le_Ic_right _ _))) (ProvCB.mp (ax_A (Ic (Ic (Ic q t) s) (Ic r s)) q (Ic p q) (Ic (Ic p q) (Ic r s)) (Nat.le_trans (Nat.le_refl _) (le_Ic_right _ _))) (ProvCB.mp (ax_A q t (Ic (Ic (Ic q t) s) (Ic r s)) p (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_refl _) (le_Ic_right _ _)) (le_Ic_left _ _)) (le_Ic_left _ _))) (m4 (Ic q t) s r))))) (ax_A (Ic r s) 0 (Ic p q) (Ic (Ic q t) s) (Nat.zero_le _))) ProvCB.truth)

private theorem m6 (p q r s : Nat) :
    ProvCB (Ic (Ic (Ic p q) (Ic r s)) (Ic (Ic p s) (Ic r s))) :=
  (ProvCB.mp (m5 (Ic s 0) p (Ic p s) (Ic r s) q) (ax_A s 0 p r (Nat.zero_le _)))

private theorem m7 (p q r s t : Nat) (h0 : q ≤ r) :
    ProvCB (Ic (Ic (Ic (Ic (Ic p q) r) t) (Ic s p)) (Ic (Ic r p) (Ic s p))) :=
  (ProvCB.mp (ProvCB.mp (m6 (Ic (Ic p q) r) t (Ic (Ic (Ic (Ic p q) r) t) (Ic s p)) (Ic (Ic r p) (Ic s p))) (m4 (Ic (Ic (Ic p q) r) t) (Ic s p) (Ic r p))) (ax_A p q r s h0))

private theorem m8 (p q : Nat) :
    ProvCB (Ic (Ic p q) (Ic p q)) :=
  (ProvCB.mp (m7 q 0 p p q (Nat.zero_le _)) (m3 (Ic q 0) p q))

private theorem m9 (p q r s t u : Nat) (h0 : q ≤ r) :
    ProvCB (Ic (Ic (Ic (Ic r p) (Ic t p)) (Ic (Ic (Ic p q) r) s)) (Ic u (Ic (Ic (Ic p q) r) s))) :=
  (ProvCB.mp (ax_A (Ic (Ic (Ic p q) r) s) (Ic t p) (Ic (Ic r p) (Ic t p)) u (Nat.le_trans (Nat.le_refl _) (le_Ic_right _ _))) (m7 p q r t s h0))

private theorem m10 (p q r s t : Nat) (h0 : r ≤ (Ic s q)) (h1 : t ≤ s) :
    ProvCB (Ic (Ic (Ic (Ic p q) r) (Ic s q)) (Ic (Ic (Ic q t) s) (Ic p q))) :=
  (ProvCB.mp (ProvCB.mp (m9 (Ic p q) r (Ic s q) (Ic (Ic (Ic q t) s) (Ic p q)) (Ic (Ic q t) s) (Ic (Ic (Ic 0 0) 0) (Ic (Ic 0 0) (Ic 0 0))) h0) (m9 q t s (Ic p q) p (Ic (Ic (Ic p q) r) (Ic s q)) h1)) (ax_A 0 0 0 0 (Nat.zero_le _)))

private theorem m11 (p q r s t : Nat) (h0 : t ≤ p) :
    ProvCB (Ic (Ic (Ic (Ic p q) r) (Ic s q)) (Ic (Ic (Ic q t) p) (Ic s q))) :=
  (ProvCB.mp (m5 (Ic (Ic s q) 0) (Ic p q) (Ic (Ic q t) p) (Ic s q) r) (m10 s q 0 p t (Nat.zero_le _) h0))

private theorem m12 (p q r s : Nat) (h0 : r ≤ s) :
    ProvCB (Ic (Ic (Ic (Ic p q) r) s) (Ic (Ic s q) (Ic p q))) :=
  (ProvCB.mp (m11 s (Ic p q) (Ic p q) (Ic s q) r h0) (m6 s (Ic p q) p q))

private theorem m13 (p q r : Nat) (h0 : q ≤ r) :
    ProvCB (Ic (Ic (Ic p q) r) (Ic (Ic r p) p)) :=
  (ProvCB.mp (m11 r p p (Ic r p) q h0) (m8 (Ic r p) p))

private theorem m14 (p q : Nat) :
    ProvCB (Ic p (Ic (Ic p q) q)) :=
  (ProvCB.mp (m3 (Ic q 0) p (Ic (Ic p q) q)) (m13 q 0 p (Nat.zero_le _)))

private theorem m15 (p q r : Nat) :
    ProvCB (Ic (Ic p q) (Ic (Ic (Ic p r) q) q)) :=
  (ProvCB.mp (m6 p r (Ic (Ic p r) q) q) (m14 (Ic p r) q))

private theorem pc_B (p q r : Nat) :
    ProvCB (Ic (Ic p q) (Ic (Ic q r) (Ic p r))) :=
  (ProvCB.mp (ProvCB.mp (m12 (Ic p q) (Ic (Ic q r) (Ic p r)) (Ic (Ic (Ic p r) q) q) (Ic (Ic (Ic p r) q) q) (Nat.le_refl _)) (ProvCB.mp (m15 (Ic p q) (Ic (Ic (Ic p r) q) q) (Ic (Ic q r) (Ic p r))) (m15 p q r))) (m12 p r q q (Nat.le_refl _)))

private theorem pc_K (a b : Nat) : ProvCB (Ic a (Ic b a)) :=
  ProvCB.mp (m3 (Ic 0 b) a (Ic b a)) (m3 0 b a)

private theorem pc_Peirce (a b : Nat) : ProvCB (Ic (Ic (Ic a b) a) a) :=
  ProvCB.mp (ProvCB.mp (pc_B (Ic (Ic a b) a) (Ic 0 a) a) (m2 a b 0))
    (ProvCB.mp (m14 0 a) ProvCB.truth)

private theorem pc_I (a : Nat) : ProvCB (Ic a a) :=
  ProvCB.mp (m3 (Ic a a) a a) (pc_Peirce a a)

private theorem pc_Contr (a b : Nat) : ProvCB (Ic (Ic a (Ic a b)) (Ic a b)) :=
  ProvCB.mp (ProvCB.mp (pc_B (Ic a (Ic a b)) (Ic (Ic (Ic a b) (Ic a b)) (Ic a b)) (Ic a b))
    (m15 a (Ic a b) b)) (ProvCB.mp (m14 (Ic (Ic a b) (Ic a b)) (Ic a b)) (m8 a b))

private theorem pc_Swap (a b c : Nat) : ProvCB (Ic (Ic a (Ic b c)) (Ic b (Ic a c))) :=
  ProvCB.mp (ProvCB.mp (pc_B (Ic a (Ic b c)) (Ic (Ic (Ic b c) c) (Ic a c)) (Ic b (Ic a c)))
    (pc_B a (Ic b c) c))
    (ProvCB.mp (pc_B b (Ic (Ic b c) c) (Ic a c)) (m14 b c))

private theorem pc_B' (a b c : Nat) : ProvCB (Ic (Ic b c) (Ic (Ic a b) (Ic a c))) :=
  ProvCB.mp (pc_Swap (Ic a b) (Ic b c) (Ic a c)) (pc_B a b c)

private theorem pc_S (a b c : Nat) :
    ProvCB (Ic (Ic a (Ic b c)) (Ic (Ic a b) (Ic a c))) := by
  have h1 : ProvCB (Ic (Ic a (Ic b c)) (Ic a (Ic (Ic a b) (Ic a c)))) :=
    ProvCB.mp (pc_B' a (Ic b c) (Ic (Ic a b) (Ic a c))) (pc_B' a b c)
  have h2 : ProvCB (Ic (Ic a (Ic b c)) (Ic (Ic a b) (Ic a (Ic a c)))) :=
    ProvCB.mp (ProvCB.mp (pc_B _ _ _) h1) (pc_Swap a (Ic a b) (Ic a c))
  have h3 : ProvCB (Ic (Ic (Ic a b) (Ic a (Ic a c))) (Ic (Ic a b) (Ic a c))) :=
    ProvCB.mp (pc_B' (Ic a b) (Ic a (Ic a c)) (Ic a c)) (pc_Contr a c)
  exact ProvCB.mp (ProvCB.mp (pc_B _ _ _) h2) h3

private theorem pc_efq (a : Nat) : ProvCB (Ic 1 a) :=
  ProvCB.mp (ProvCB.mp (pc_B 1 (Nc (Uc 0 (Nc (Uc 0 a)))) a)
    (pc_K 1 (Uc 0 (Nc (Uc 0 a))))) (ProvCB.ax_h1 a 0)

/-! ### Deduction System `ProvCtx` for `ProvCB` -/

private abbrev ProvCtx (Γ : List Nat) (a : Nat) : Prop :=
  ProvCB (Γ.foldr Ic a)

private theorem ctx_lift {Γ : List Nat} {a : Nat} (h : ProvCB a) : ProvCtx Γ a := by
  induction Γ with
  | nil => exact h
  | cons g gs ih => exact ProvCB.mp (pc_K _ g) ih

private theorem pc_B_mp {a b c : Nat} (h1 : ProvCB (Ic a b)) (h2 : ProvCB (Ic b c)) :
    ProvCB (Ic a c) :=
  ProvCB.mp (ProvCB.mp (pc_B a b c) h1) h2

private theorem pc_lift_imp2 {g x y z : Nat} (h : ProvCB (Ic x (Ic y z))) :
    ProvCB (Ic (Ic g x) (Ic (Ic g y) (Ic g z))) :=
  pc_B_mp (ProvCB.mp (pc_B' g x (Ic y z)) h) (pc_S g y z)

private theorem ctx_mp_gen (Γ : List Nat) (a b : Nat) :
    ProvCB (Ic (Γ.foldr Ic (Ic a b)) (Ic (Γ.foldr Ic a) (Γ.foldr Ic b))) := by
  induction Γ with
  | nil => exact pc_I (Ic a b)
  | cons g gs ih => exact pc_lift_imp2 ih

private theorem ctx_impE {Γ : List Nat} {a b : Nat}
    (hab : ProvCtx Γ (Ic a b)) (ha : ProvCtx Γ a) : ProvCtx Γ b :=
  ProvCB.mp (ProvCB.mp (ctx_mp_gen Γ a b) hab) ha

private theorem ctx_impI_gen (Γ : List Nat) (a b : Nat) :
    ProvCB (Ic (Ic a (Γ.foldr Ic b)) (Γ.foldr Ic (Ic a b))) := by
  induction Γ with
  | nil => exact pc_I (Ic a b)
  | cons g gs ih =>
    exact pc_B_mp (pc_Swap a g (gs.foldr Ic b)) (ProvCB.mp (pc_B' g _ _) ih)

private theorem ctx_impI {Γ : List Nat} {a b : Nat} (h : ProvCtx (a :: Γ) b) :
    ProvCtx Γ (Ic a b) :=
  ProvCB.mp (ctx_impI_gen Γ a b) h

private theorem ctx_impE_gen (Γ : List Nat) (a b : Nat) :
    ProvCB (Ic (Γ.foldr Ic (Ic a b)) (Ic a (Γ.foldr Ic b))) := by
  induction Γ with
  | nil => exact pc_I (Ic a b)
  | cons g gs ih =>
    exact pc_B_mp (ProvCB.mp (pc_B' g _ _) ih) (pc_Swap g a (gs.foldr Ic b))

private theorem ctx_impE_head {Γ : List Nat} {a b : Nat} (h : ProvCtx Γ (Ic a b)) :
    ProvCtx (a :: Γ) b :=
  ProvCB.mp (ctx_impE_gen Γ a b) h

private theorem ctx_mem {Γ : List Nat} {a : Nat} (h : a ∈ Γ) : ProvCtx Γ a := by
  induction Γ with
  | nil => cases h
  | cons g gs ih =>
    cases h with
    | head => exact ctx_impE_head (ctx_lift (pc_I _))
    | tail _ h' => exact ProvCB.mp (pc_K _ g) (ih h')

private theorem ctx_wk {Γ Δ : List Nat} {a : Nat}
    (hsub : ∀ x, x ∈ Γ → x ∈ Δ) (h : ProvCtx Γ a) : ProvCtx Δ a := by
  induction Γ generalizing a with
  | nil => exact ctx_lift h
  | cons g gs ih =>
    have h1 : ProvCtx gs (Ic g a) := ctx_impI h
    have h2 : ProvCtx Δ (Ic g a) := ih (fun x hx => hsub x (List.mem_cons_of_mem g hx)) h1
    exact ctx_impE h2 (ctx_mem (hsub g List.mem_cons_self))

private theorem ctx_efq {Γ : List Nat} {a : Nat} (h : ProvCtx Γ 1) : ProvCtx Γ a :=
  ctx_impE (ctx_lift (pc_efq a)) h

private theorem ctx_pc {Γ : List Nat} (a b : Nat) : ProvCtx Γ (Ic (Ic (Ic a b) a) a) :=
  ctx_lift (pc_Peirce a b)

private theorem ctx_byContra {Γ : List Nat} {a : Nat} (h : ProvCtx (Nc a :: Γ) 1) :
    ProvCtx Γ a := by
  have h1 : ProvCtx (Nc a :: Γ) a := ctx_efq h
  exact ctx_impE (ctx_pc a 1) (ctx_impI h1)

private theorem ctx_notI {Γ : List Nat} {a : Nat} (h : ProvCtx (a :: Γ) 1) :
    ProvCtx Γ (Nc a) := ctx_impI h

private theorem ctx_notE {Γ : List Nat} {a : Nat} (hn : ProvCtx Γ (Nc a)) (ha : ProvCtx Γ a) :
    ProvCtx Γ 1 := ctx_impE hn ha

private theorem ctx_dne {Γ : List Nat} {a : Nat} (h : ProvCtx Γ (Nc (Nc a))) : ProvCtx Γ a :=
  ctx_byContra (ctx_notE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h) (ctx_mem List.mem_cons_self))

private theorem ctx_andI {Γ : List Nat} {a b : Nat} (ha : ProvCtx Γ a) (hb : ProvCtx Γ b) :
    ProvCtx Γ (AndC a b) := by
  unfold AndC
  apply ctx_notI
  have h1 : ProvCtx (Ic a (Nc b) :: Γ) (Nc b) :=
    ctx_impE (ctx_mem List.mem_cons_self) (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) ha)
  exact ctx_notE h1 (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hb)

private theorem ctx_andE1 {Γ : List Nat} {a b : Nat} (h : ProvCtx Γ (AndC a b)) : ProvCtx Γ a := by
  unfold AndC at h
  apply ctx_byContra
  refine ctx_notE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h) ?_
  apply ctx_impI
  exact ctx_efq (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self))

private theorem ctx_andE2 {Γ : List Nat} {a b : Nat} (h : ProvCtx Γ (AndC a b)) : ProvCtx Γ b := by
  unfold AndC at h
  apply ctx_byContra
  refine ctx_notE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h) ?_
  apply ctx_impI
  exact ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem ctx_orI1 {Γ : List Nat} {a b : Nat} (ha : ProvCtx Γ a) : ProvCtx Γ (OrC a b) := by
  unfold OrC
  apply ctx_impI
  exact ctx_efq (ctx_notE (ctx_mem List.mem_cons_self) (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) ha))

private theorem ctx_orI2 {Γ : List Nat} {a b : Nat} (hb : ProvCtx Γ b) : ProvCtx Γ (OrC a b) := by
  unfold OrC
  apply ctx_impI
  exact ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hb

private theorem ctx_orE {Γ : List Nat} {a b c : Nat}
    (hor : ProvCtx Γ (OrC a b)) (ha : ProvCtx (a :: Γ) c) (hb : ProvCtx (b :: Γ) c) :
    ProvCtx Γ c := by
  unfold OrC at hor
  apply ctx_byContra
  have hna : ProvCtx (Nc c :: Γ) (Nc a) := by
    apply ctx_notI
    exact ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_wk (fun x hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ hx' => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')) ha)
  have hbb : ProvCtx (Nc c :: Γ) b :=
    ctx_impE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hor) hna
  have hc : ProvCtx (Nc c :: Γ) c :=
    ctx_impE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) (ctx_impI hb)) hbb
  exact ctx_notE (ctx_mem List.mem_cons_self) hc

private theorem ctx_iffI {Γ : List Nat} {a b : Nat}
    (h1 : ProvCtx (a :: Γ) b) (h2 : ProvCtx (b :: Γ) a) : ProvCtx Γ (IffC a b) :=
  ctx_andI (ctx_impI h1) (ctx_impI h2)

private theorem ctx_iffMP {Γ : List Nat} {a b : Nat}
    (h : ProvCtx Γ (IffC a b)) (ha : ProvCtx Γ a) : ProvCtx Γ b :=
  ctx_impE (ctx_andE1 h) ha

private theorem ctx_iffMPR {Γ : List Nat} {a b : Nat}
    (h : ProvCtx Γ (IffC a b)) (hb : ProvCtx Γ b) : ProvCtx Γ a :=
  ctx_impE (ctx_andE2 h) hb

private theorem pc_andE1 {a b : Nat} (h : ProvCB (AndC a b)) : ProvCB a :=
  ctx_andE1 (Γ := []) h

private theorem pc_andE2 {a b : Nat} (h : ProvCB (AndC a b)) : ProvCB b :=
  ctx_andE2 (Γ := []) h

private theorem pc_andI {a b : Nat} (ha : ProvCB a) (hb : ProvCB b) : ProvCB (AndC a b) :=
  ctx_andI (Γ := []) ha hb

private theorem pc_impI {a b : Nat} (h : ProvCtx [a] b) : ProvCB (Ic a b) := h

private theorem pc_iffI {a b : Nat} (h1 : ProvCtx [a] b) (h2 : ProvCtx [b] a) : ProvCB (IffC a b) :=
  ctx_iffI (Γ := []) h1 h2

private theorem pc_iff_refl (a : Nat) : ProvCB (IffC a a) :=
  pc_iffI (ctx_mem List.mem_cons_self) (ctx_mem List.mem_cons_self)

private theorem pc_iff_symm {a b : Nat} (h : ProvCB (IffC a b)) : ProvCB (IffC b a) :=
  pc_iffI (ctx_iffMPR (ctx_lift h) (ctx_mem List.mem_cons_self))
    (ctx_iffMP (ctx_lift h) (ctx_mem List.mem_cons_self))

private theorem pc_iff_trans {a b c : Nat} (h1 : ProvCB (IffC a b)) (h2 : ProvCB (IffC b c)) :
    ProvCB (IffC a c) :=
  pc_iffI
    (ctx_iffMP (ctx_lift h2) (ctx_iffMP (ctx_lift h1) (ctx_mem List.mem_cons_self)))
    (ctx_iffMPR (ctx_lift h1) (ctx_iffMPR (ctx_lift h2) (ctx_mem List.mem_cons_self)))

/-! ### Section 2: Quantifier Rules, Vacuity, Bidirectional `Ec` Rewrites, and `Mc ↔ chiMem` -/

private abbrev Vac (v a : Nat) : Prop := ProvCB (Ic a (Uc v a))

private theorem uc_imp (v : Nat) {a b : Nat} (h : ProvCB (Ic a b)) :
    ProvCB (Ic (Uc v a) (Uc v b)) :=
  ProvCB.mp (ProvCB.mp (pc_Swap _ _ _) (ProvCB.ax_h6 b v a)) (ProvCB.gen v h)

private theorem uc_iff (v : Nat) {a b : Nat} (h : ProvCB (IffC a b)) :
    ProvCB (IffC (Uc v a) (Uc v b)) :=
  pc_iffI
    (ctx_impE (ctx_lift (uc_imp v (pc_andE1 h))) (ctx_mem List.mem_cons_self))
    (ctx_impE (ctx_lift (uc_imp v (pc_andE2 h))) (ctx_mem List.mem_cons_self))

private theorem ex_imp (v : Nat) {a b : Nat} (h : ProvCB (Ic a b)) :
    ProvCB (Ic (ExC v a) (ExC v b)) := by
  have h1 : ProvCB (Ic (Nc b) (Nc a)) :=
    pc_impI (ctx_notI (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_impE (ctx_lift h) (ctx_mem List.mem_cons_self))))
  have h2 : ProvCB (Ic (Uc v (Nc b)) (Uc v (Nc a))) := uc_imp v h1
  unfold ExC
  exact pc_impI (ctx_notI (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    (ctx_impE (ctx_lift h2) (ctx_mem List.mem_cons_self))))

private theorem ex_iff (v : Nat) {a b : Nat} (h : ProvCB (IffC a b)) :
    ProvCB (IffC (ExC v a) (ExC v b)) :=
  pc_iffI
    (ctx_impE (ctx_lift (ex_imp v (pc_andE1 h))) (ctx_mem List.mem_cons_self))
    (ctx_impE (ctx_lift (ex_imp v (pc_andE2 h))) (ctx_mem List.mem_cons_self))

private theorem uc_gen_ctx (v : Nat) {Γ : List Nat} {a : Nat}
    (hvac : ∀ g, g ∈ Γ → Vac v g) (h : ProvCtx Γ a) : ProvCtx Γ (Uc v a) := by
  induction Γ generalizing a with
  | nil => exact ProvCB.gen v h
  | cons g gs ih =>
    have h1 : ProvCtx gs (Uc v (Ic g a)) :=
      ih (fun x hx => hvac x (List.mem_cons_of_mem g hx)) (ctx_impI h)
    have h2 : ProvCtx gs (Ic (Uc v g) (Uc v a)) := by
      have hdist : ProvCB (Ic (Uc v (Ic g a)) (Ic (Uc v g) (Uc v a))) :=
        ProvCB.mp (pc_Swap _ _ _) (ProvCB.ax_h6 a v g)
      exact ctx_impE (ctx_lift hdist) h1
    have hvg : Vac v g := hvac g List.mem_cons_self
    exact ctx_impE_head (ctx_impI (ctx_impE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
      (ctx_impE (ctx_lift hvg) (ctx_mem List.mem_cons_self))))

private theorem vac_neg {v a : Nat} (h : Vac v a) : Vac v (Nc a) := by
  have h1 : ProvCB (Ic (Nc (Uc v a)) (Nc a)) :=
    pc_impI (ctx_notI (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_impE (ctx_lift h) (ctx_mem List.mem_cons_self))))
  have h2 : ProvCB (Ic (Uc v (Nc (Uc v a))) (Uc v (Nc a))) := uc_imp v h1
  have h3 : ProvCB (Ic (Nc a) (Uc v (Nc (Uc v a)))) := by
    apply pc_impI
    apply ctx_byContra
    exact ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_impE (ctx_lift (ProvCB.ax_h1 a v)) (ctx_mem List.mem_cons_self))
  exact pc_B_mp h3 h2

private theorem vac_of_prov {v a : Nat} (h : ProvCB a) : Vac v a :=
  ProvCB.mp (pc_K _ a) (ProvCB.gen v h)

private theorem vac_0 (v : Nat) : Vac v 0 := vac_of_prov ProvCB.truth
private theorem vac_1 (v : Nat) : Vac v 1 := pc_efq (Uc v 1)

private theorem vac_ic {v a b : Nat} (ha : Vac v a) (hb : Vac v b) : Vac v (Ic a b) := by
  have hna : Vac v (Nc a) := vac_neg ha
  apply pc_impI
  have hcase : ProvCtx [Ic a b] (OrC (Nc a) b) := by
    unfold OrC
    apply ctx_impI
    exact ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_dne (ctx_mem List.mem_cons_self))
  refine ctx_orE hcase ?_ ?_
  · have h1 : ProvCtx [Nc a, Ic a b] (Uc v (Nc a)) :=
      ctx_impE (ctx_lift hna) (ctx_mem List.mem_cons_self)
    have h2 : ProvCB (Ic (Nc a) (Ic a b)) :=
      pc_impI (ctx_impI (ctx_efq (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_mem List.mem_cons_self))))
    exact ctx_impE (ctx_lift (uc_imp v h2)) h1
  · have h1 : ProvCtx [b, Ic a b] (Uc v b) :=
      ctx_impE (ctx_lift hb) (ctx_mem List.mem_cons_self)
    exact ctx_impE (ctx_lift (uc_imp v (pc_K b a))) h1

private theorem vac_and {v a b : Nat} (ha : Vac v a) (hb : Vac v b) : Vac v (AndC a b) :=
  vac_neg (vac_ic ha (vac_neg hb))

private theorem vac_or {v a b : Nat} (ha : Vac v a) (hb : Vac v b) : Vac v (OrC a b) :=
  vac_ic (vac_neg ha) hb

private theorem vac_iff {v a b : Nat} (ha : Vac v a) (hb : Vac v b) : Vac v (IffC a b) :=
  vac_and (vac_ic ha hb) (vac_ic hb ha)

private theorem vac_uc {v w a : Nat} (ha : Vac v a) : Vac v (Uc w a) :=
  pc_B_mp (uc_imp w ha) (ProvCB.ax_h2 a w v)

private theorem vac_ex {v w a : Nat} (ha : Vac v a) : Vac v (ExC w a) :=
  vac_neg (vac_uc (vac_neg ha))

private theorem vac_of_iff {v a b : Nat} (hiff : ProvCB (IffC a b)) (ha : Vac v a) : Vac v b := by
  have h1 : ProvCB (Ic b a) := pc_andE2 hiff
  have h2 : ProvCB (Ic (Uc v a) (Uc v b)) := uc_imp v (pc_andE1 hiff)
  exact pc_B_mp (pc_B_mp h1 ha) h2

private theorem ex_elim_ctx (v : Nat) {Γ : List Nat} {a c : Nat}
    (hvac : ∀ g, g ∈ Γ → Vac v g) (hvacC : Vac v c)
    (hex : ProvCtx Γ (ExC v a)) (hbody : ProvCtx (a :: Γ) c) : ProvCtx Γ c := by
  apply ctx_byContra
  have hna : ProvCtx (Nc c :: Γ) (Nc a) := by
    apply ctx_notI
    exact ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_wk (fun x hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ hx' => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')) hbody)
  have huc : ProvCtx (Nc c :: Γ) (Uc v (Nc a)) :=
    uc_gen_ctx v (fun x hx => by
      cases hx with
      | head => exact vac_neg hvacC
      | tail _ hx' => exact hvac x hx') hna
  exact ctx_notE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hex) huc

private theorem gate_unpack (a b c : Nat) (h1 : c ≠ a) (h2 : c ≠ b) :
    Vac c (Ec a b) ∧ Vac c (Mc a b) ∧ ProvCB (Nc (Uc c (gateG a b c))) := by
  have hg : ProvCB (gateF a b c) := ProvCB.ax_gate a b c h1 h2
  unfold gateF at hg
  refine ⟨?_, ?_, ?_⟩
  · show ProvCtx [] _; apply ctx_byContra
    refine ctx_notE (ctx_lift hg) (ctx_impI (ctx_impI ?_))
    exact ctx_efq (ctx_notE (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)))
  · show ProvCtx [] _; apply ctx_byContra
    refine ctx_notE (ctx_lift hg) (ctx_impI (ctx_impI ?_))
    exact ctx_efq (ctx_notE (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (ctx_mem List.mem_cons_self))
  · show ProvCtx [] _; apply ctx_notI
    refine ctx_notE (ctx_lift hg) (ctx_impI (ctx_impI ?_))
    exact ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem vac_Ec (a b v : Nat) (h1 : v ≠ a) (h2 : v ≠ b) : Vac v (Ec a b) :=
  (gate_unpack a b v h1 h2).1

private theorem vac_Mc (a b v : Nat) (h1 : v ≠ a) (h2 : v ≠ b) : Vac v (Mc a b) :=
  (gate_unpack a b v h1 h2).2.1

private theorem gate_hull (a b c : Nat) (h1 : c ≠ a) (h2 : c ≠ b) :
    ProvCB (ExC c (Nc (gateG a b c))) := by
  have h : ProvCB (Nc (Uc c (gateG a b c))) := (gate_unpack a b c h1 h2).2.2
  have hne : ProvCB (Ic (Nc (Nc (gateG a b c))) (gateG a b c)) :=
    pc_impI (ctx_dne (ctx_mem List.mem_cons_self))
  unfold ExC
  show ProvCtx [] _; apply ctx_notI
  exact ctx_notE (ctx_lift h) (ctx_impE (ctx_lift (uc_imp c hne)) (ctx_mem List.mem_cons_self))

/-! #### Bidirectional `Ec` Rewrites via Pointed Hulls (`gateF`) -/

private theorem hull_to_all (a b c : Nat) (hvb : Vac b c) :
    ProvCB (Ic (Nc (gateG a b c)) (AndC (Ic c (Mc a c)) (Uc a (Ic (Mc a c) c)))) := by
  let hb := Nc (Uc b (Ic c (Nc (Uc b (Ic (Uc c (Ic (Mc c b) (Mc c a)))
        (Uc a (Ic c (Nc (Uc a (Ic c (Nc (Mc a c))))))))))))
  apply pc_impI
  have hlhs : ProvCtx [Nc (gateG a b c)] (Uc a (Ic (Mc a c) hb)) := by
    apply ctx_byContra
    refine ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    unfold gateG; apply ctx_impI
    exact ctx_efq (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self))
  have hrhs : ProvCtx [Nc (gateG a b c)] (Ic c (Mc a c)) := by
    apply ctx_byContra
    refine ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    unfold gateG; apply ctx_impI
    exact ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ctx_andI hrhs ?_
  have hstep : ProvCB (Ic (Ic (Mc a c) hb) (Ic (Mc a c) c)) := by
    apply pc_impI; apply ctx_impI
    have hbody : ProvCtx [Mc a c, Ic (Mc a c) hb] hb :=
      ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self)
    apply ctx_byContra
    have hnc : ProvCtx [Nc c, Mc a c, Ic (Mc a c) hb] (Uc b (Nc c)) :=
      ctx_impE (ctx_lift (vac_neg hvb)) (ctx_mem List.mem_cons_self)
    have hkill : ProvCB (Ic (Nc c) (Ic c (Nc (Uc b (Ic (Uc c (Ic (Mc c b) (Mc c a)))
        (Uc a (Ic c (Nc (Uc a (Ic c (Nc (Mc a c)))))))))))) :=
      pc_impI (ctx_impI (ctx_efq (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_mem List.mem_cons_self))))
    exact ctx_notE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hbody)
      (ctx_impE (ctx_lift (uc_imp b hkill)) hnc)
  exact ctx_impE (ctx_lift (uc_imp a hstep)) hlhs

private theorem back3_ne {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) :
    ProvCB (Ic (Ec x y) (Ic (Mc y z) (Mc x z))) := by
  let c := Ic (Ic y y) (Nc (Mc x z))
  let b := c + 1
  have hmc_lt : x < Mc x z ∧ z < Mc x z := lt_Mc x z
  have hnc_lt : Mc x z < Nc (Mc x z) := (lt_Ic_of_pos (Mc x z) 1 (by omega)).1
  have hc_lt : Ic y y < c ∧ Nc (Mc x z) < c := lt_Ic_of_pos (Ic y y) (Nc (Mc x z)) (by omega)
  have hy_le : y ≤ Ic y y := le_Ic_left y y
  have hcx : c ≠ x := by omega
  have hcy : c ≠ y := by omega
  have hcz : c ≠ z := by omega
  have hcb : c ≠ b := by omega
  have hbx : b ≠ x := by omega
  have hbz : b ≠ z := by omega
  have hvb : Vac b c := vac_ic (vac_of_prov (pc_I y)) (vac_neg (vac_Mc x z b hbx hbz))
  have hgh : ProvCB (ExC c (Nc (gateG x b c))) := gate_hull x b c hcx hcb
  apply pc_impI; apply ctx_impI
  apply ctx_byContra
  refine ex_elim_ctx c (Γ := [Nc (Mc x z), Mc y z, Ec x y]) ?_ (vac_1 c) (ctx_lift hgh) ?_
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact vac_neg (vac_Mc x z c hcx hcz)
    · exact vac_Mc y z c hcy hcz
    · exact vac_Ec x y c hcx hcy
  · have hpair : ProvCtx [Nc (gateG x b c), Nc (Mc x z), Mc y z, Ec x y]
        (AndC (Ic c (Mc x c)) (Uc x (Ic (Mc x c) c))) :=
      ctx_impE (ctx_lift (hull_to_all x b c hvb)) (ctx_mem List.mem_cons_self)
    have hc_hold : ProvCtx [Nc (gateG x b c), Nc (Mc x z), Mc y z, Ec x y] c :=
      ctx_impI (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hmxc : ProvCtx [Nc (gateG x b c), Nc (Mc x z), Mc y z, Ec x y] (Mc x c) :=
      ctx_impE (ctx_andE1 hpair) hc_hold
    have hmyc : ProvCtx [Nc (gateG x b c), Nc (Mc x z), Mc y z, Ec x y] (Mc y c) :=
      ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 x c y)) hmxc)
        (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hall : ProvCtx [Nc (gateG x b c), Nc (Mc x z), Mc y z, Ec x y] (Uc x (Ic (Mc x c) c)) :=
      ctx_andE2 hpair
    have hbody : ProvCtx [Mc y c, Mc y z] (Ic (Ic (Mc x c) c) (Nc (Ec y x))) := by
      apply ctx_impI; apply ctx_notI
      -- ctx: [Ec y x, Ic (Mc x c) c, Mc y c, Mc y z]
      have hmxc' : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc y z] (Mc x c) :=
        ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 y c x))
          (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (ctx_mem List.mem_cons_self)
      have hc' : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc y z] c :=
        ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hmxc'
      have hnm : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc y z] (Nc (Mc x z)) :=
        ctx_impE hc' (ctx_lift (pc_I y))
      have hmxz : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc y z] (Mc x z) :=
        ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 y z x))
          (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
          (ctx_mem List.mem_cons_self)
      exact ctx_notE hnm hmxz
    have huc_body : ProvCtx [Mc y c, Mc y z] (Uc x (Ic (Ic (Mc x c) c) (Nc (Ec y x)))) :=
      uc_gen_ctx x (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact vac_Mc y c x hxy (Ne.symm hcx)
        · exact vac_Mc y z x hxy hxz) hbody
    have huc_body' : ProvCtx [Nc (gateG x b c), Nc (Mc x z), Mc y z, Ec x y]
        (Uc x (Ic (Ic (Mc x c) c) (Nc (Ec y x)))) :=
      ctx_impE (ctx_impE (ctx_lift huc_body) hmyc)
        (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have huc_neg : ProvCtx [Nc (gateG x b c), Nc (Mc x z), Mc y z, Ec x y] (Uc x (Nc (Ec y x))) :=
      ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h6 (Nc (Ec y x)) x (Ic (Mc x c) c))) hall) huc_body'
    exact ctx_notE (ctx_lift (ProvCB.ax_h5 y x)) huc_neg

private theorem back4_ne {x y z : Nat} (hxy : x ≠ y) (hxz : x ≠ z) :
    ProvCB (Ic (Ec x y) (Ic (Mc z y) (Mc z x))) := by
  let c := Ic (Ic y y) (Nc (Mc z x))
  let b := c + 1
  have hmc_lt : z < Mc z x ∧ x < Mc z x := lt_Mc z x
  have hnc_lt : Mc z x < Nc (Mc z x) := (lt_Ic_of_pos (Mc z x) 1 (by omega)).1
  have hc_lt : Ic y y < c ∧ Nc (Mc z x) < c := lt_Ic_of_pos (Ic y y) (Nc (Mc z x)) (by omega)
  have hy_le : y ≤ Ic y y := le_Ic_left y y
  have hcx : c ≠ x := by omega
  have hcy : c ≠ y := by omega
  have hcz : c ≠ z := by omega
  have hcb : c ≠ b := by omega
  have hbx : b ≠ x := by omega
  have hbz : b ≠ z := by omega
  have hvb : Vac b c := vac_ic (vac_of_prov (pc_I y)) (vac_neg (vac_Mc z x b hbz hbx))
  have hgh : ProvCB (ExC c (Nc (gateG x b c))) := gate_hull x b c hcx hcb
  apply pc_impI; apply ctx_impI
  apply ctx_byContra
  refine ex_elim_ctx c (Γ := [Nc (Mc z x), Mc z y, Ec x y]) ?_ (vac_1 c) (ctx_lift hgh) ?_
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact vac_neg (vac_Mc z x c hcz hcx)
    · exact vac_Mc z y c hcz hcy
    · exact vac_Ec x y c hcx hcy
  · have hpair : ProvCtx [Nc (gateG x b c), Nc (Mc z x), Mc z y, Ec x y]
        (AndC (Ic c (Mc x c)) (Uc x (Ic (Mc x c) c))) :=
      ctx_impE (ctx_lift (hull_to_all x b c hvb)) (ctx_mem List.mem_cons_self)
    have hc_hold : ProvCtx [Nc (gateG x b c), Nc (Mc z x), Mc z y, Ec x y] c :=
      ctx_impI (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hmxc : ProvCtx [Nc (gateG x b c), Nc (Mc z x), Mc z y, Ec x y] (Mc x c) :=
      ctx_impE (ctx_andE1 hpair) hc_hold
    have hmyc : ProvCtx [Nc (gateG x b c), Nc (Mc z x), Mc z y, Ec x y] (Mc y c) :=
      ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 x c y)) hmxc)
        (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hall : ProvCtx [Nc (gateG x b c), Nc (Mc z x), Mc z y, Ec x y] (Uc x (Ic (Mc x c) c)) :=
      ctx_andE2 hpair
    have hbody : ProvCtx [Mc y c, Mc z y] (Ic (Ic (Mc x c) c) (Nc (Ec y x))) := by
      apply ctx_impI; apply ctx_notI
      have hmxc' : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc z y] (Mc x c) :=
        ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 y c x))
          (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (ctx_mem List.mem_cons_self)
      have hc' : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc z y] c :=
        ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hmxc'
      have hnm : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc z y] (Nc (Mc z x)) :=
        ctx_impE hc' (ctx_lift (pc_I y))
      have hmzx : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc z y] (Mc z x) :=
        ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h4 y x z)) (ctx_mem List.mem_cons_self))
          (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      exact ctx_notE hnm hmzx
    have huc_body : ProvCtx [Mc y c, Mc z y] (Uc x (Ic (Ic (Mc x c) c) (Nc (Ec y x)))) :=
      uc_gen_ctx x (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact vac_Mc y c x hxy (Ne.symm hcx)
        · exact vac_Mc z y x hxz hxy) hbody
    have huc_body' : ProvCtx [Nc (gateG x b c), Nc (Mc z x), Mc z y, Ec x y]
        (Uc x (Ic (Ic (Mc x c) c) (Nc (Ec y x)))) :=
      ctx_impE (ctx_impE (ctx_lift huc_body) hmyc)
        (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have huc_neg : ProvCtx [Nc (gateG x b c), Nc (Mc z x), Mc z y, Ec x y] (Uc x (Nc (Ec y x))) :=
      ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h6 (Nc (Ec y x)) x (Ic (Mc x c) c))) hall) huc_body'
    exact ctx_notE (ctx_lift (ProvCB.ax_h5 y x)) huc_neg

private theorem back_diag {x y : Nat} (hxy : x ≠ y) :
    ProvCB (Ic (Ec x y) (Ic (Mc y y) (Mc x x))) := by
  let c := Ic (Ic y y) (Nc (Mc x x))
  let b := c + 1
  have hmc_lt : x < Mc x x := (lt_Mc x x).1
  have hnc_lt : Mc x x < Nc (Mc x x) := (lt_Ic_of_pos (Mc x x) 1 (by omega)).1
  have hc_lt : Ic y y < c ∧ Nc (Mc x x) < c := lt_Ic_of_pos (Ic y y) (Nc (Mc x x)) (by omega)
  have hy_le : y ≤ Ic y y := le_Ic_left y y
  have hcx : c ≠ x := by omega
  have hcy : c ≠ y := by omega
  have hcb : c ≠ b := by omega
  have hbx : b ≠ x := by omega
  have hvb : Vac b c := vac_ic (vac_of_prov (pc_I y)) (vac_neg (vac_Mc x x b hbx hbx))
  have hgh : ProvCB (ExC c (Nc (gateG x b c))) := gate_hull x b c hcx hcb
  apply pc_impI; apply ctx_impI
  apply ctx_byContra
  refine ex_elim_ctx c (Γ := [Nc (Mc x x), Mc y y, Ec x y]) ?_ (vac_1 c) (ctx_lift hgh) ?_
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact vac_neg (vac_Mc x x c hcx hcx)
    · exact vac_Mc y y c hcy hcy
    · exact vac_Ec x y c hcx hcy
  · have hpair : ProvCtx [Nc (gateG x b c), Nc (Mc x x), Mc y y, Ec x y]
        (AndC (Ic c (Mc x c)) (Uc x (Ic (Mc x c) c))) :=
      ctx_impE (ctx_lift (hull_to_all x b c hvb)) (ctx_mem List.mem_cons_self)
    have hc_hold : ProvCtx [Nc (gateG x b c), Nc (Mc x x), Mc y y, Ec x y] c :=
      ctx_impI (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hmxc : ProvCtx [Nc (gateG x b c), Nc (Mc x x), Mc y y, Ec x y] (Mc x c) :=
      ctx_impE (ctx_andE1 hpair) hc_hold
    have hmyc : ProvCtx [Nc (gateG x b c), Nc (Mc x x), Mc y y, Ec x y] (Mc y c) :=
      ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 x c y)) hmxc)
        (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hall : ProvCtx [Nc (gateG x b c), Nc (Mc x x), Mc y y, Ec x y] (Uc x (Ic (Mc x c) c)) :=
      ctx_andE2 hpair
    have hbody : ProvCtx [Mc y c, Mc y y] (Ic (Ic (Mc x c) c) (Nc (Ec y x))) := by
      apply ctx_impI; apply ctx_notI
      have hmxc' : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc y y] (Mc x c) :=
        ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 y c x))
          (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (ctx_mem List.mem_cons_self)
      have hc' : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc y y] c :=
        ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hmxc'
      have hnm : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc y y] (Nc (Mc x x)) :=
        ctx_impE hc' (ctx_lift (pc_I y))
      have hmxy : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc y y] (Mc x y) :=
        ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 y y x))
          (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
          (ctx_mem List.mem_cons_self)
      have hmxx : ProvCtx [Ec y x, Ic (Mc x c) c, Mc y c, Mc y y] (Mc x x) :=
        ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h4 y x x)) (ctx_mem List.mem_cons_self)) hmxy
      exact ctx_notE hnm hmxx
    have huc_body : ProvCtx [Mc y c, Mc y y] (Uc x (Ic (Ic (Mc x c) c) (Nc (Ec y x)))) :=
      uc_gen_ctx x (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact vac_Mc y c x hxy (Ne.symm hcx)
        · exact vac_Mc y y x hxy hxy) hbody
    have huc_body' : ProvCtx [Nc (gateG x b c), Nc (Mc x x), Mc y y, Ec x y]
        (Uc x (Ic (Ic (Mc x c) c) (Nc (Ec y x)))) :=
      ctx_impE (ctx_impE (ctx_lift huc_body) hmyc)
        (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have huc_neg : ProvCtx [Nc (gateG x b c), Nc (Mc x x), Mc y y, Ec x y] (Uc x (Nc (Ec y x))) :=
      ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h6 (Nc (Ec y x)) x (Ic (Mc x c) c))) hall) huc_body'
    exact ctx_notE (ctx_lift (ProvCB.ax_h5 y x)) huc_neg

private theorem eq_mem_left (x y z : Nat) :
    ProvCB (Ic (Ec x y) (IffC (Mc x z) (Mc y z))) := by
  by_cases hxy : x = y
  · subst hxy; exact ProvCB.mp (pc_K _ _) (pc_iff_refl (Mc x z))
  · apply pc_impI; apply ctx_iffI
    · exact ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 x z y)) (ctx_mem List.mem_cons_self))
        (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    · by_cases hxz : x = z
      · subst hxz
        have hmyy : ProvCtx [Mc y x, Ec x y] (Mc y y) :=
          ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h4 x y y))
            (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)))
            (ctx_mem List.mem_cons_self)
        exact ctx_impE (ctx_impE (ctx_lift (back_diag hxy))
          (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))) hmyy
      · exact ctx_impE (ctx_impE (ctx_lift (back3_ne hxy hxz))
          (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)))
          (ctx_mem List.mem_cons_self)

private theorem eq_mem_right (x y z : Nat) :
    ProvCB (Ic (Ec x y) (IffC (Mc z x) (Mc z y))) := by
  by_cases hxy : x = y
  · subst hxy; exact ProvCB.mp (pc_K _ _) (pc_iff_refl (Mc z x))
  · apply pc_impI; apply ctx_iffI
    · exact ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h4 x y z))
        (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)))
        (ctx_mem List.mem_cons_self)
    · by_cases hxz : x = z
      · subst hxz
        have hmyy : ProvCtx [Mc x y, Ec x y] (Mc y y) :=
          ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 x y y)) (ctx_mem List.mem_cons_self))
            (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        exact ctx_impE (ctx_impE (ctx_lift (back_diag hxy))
          (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))) hmyy
      · exact ctx_impE (ctx_impE (ctx_lift (back4_ne hxy hxz))
          (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)))
          (ctx_mem List.mem_cons_self)

/-! #### `Ec`-to-`chiEq`, `UI_fresh` / `Ex_intro`, and `Mc ↔ chiMem` -/

private theorem ui_of_ec_subst {v t a b : Nat}
    (_hvt : v ≠ t) (hvb : Vac v b) (hsub : ProvCB (Ic (Ec t v) (IffC b a))) :
    ProvCB (Ic (Uc v a) b) := by
  apply pc_impI; apply ctx_byContra
  have hstep : ProvCtx [Nc b] (Ic a (Nc (Ec t v))) := by
    apply ctx_impI; apply ctx_notI
    have hb : ProvCtx [Ec t v, a, Nc b] b :=
      ctx_iffMPR (ctx_impE (ctx_lift hsub) (ctx_mem List.mem_cons_self))
        (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ctx_notE (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hb
  have huc : ProvCtx [Nc b] (Uc v (Ic a (Nc (Ec t v)))) :=
    uc_gen_ctx v (fun g hg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; exact vac_neg hvb) hstep
  have huc' : ProvCtx [Nc b, Uc v a] (Uc v (Ic a (Nc (Ec t v)))) :=
    ctx_wk (fun _ hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact List.mem_cons_self) huc
  have hkill : ProvCtx [Nc b, Uc v a] (Uc v (Nc (Ec t v))) :=
    ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h6 (Nc (Ec t v)) v a))
      (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))) huc'
  exact ctx_notE (ctx_lift (ProvCB.ax_h5 t v)) hkill

private theorem ex_intro_of_ec_subst {v t a b : Nat}
    (hvt : v ≠ t) (hvb : Vac v b) (hsub : ProvCB (Ic (Ec t v) (IffC b a))) :
    ProvCB (Ic b (ExC v a)) := by
  have hsub_neg : ProvCB (Ic (Ec t v) (IffC (Nc b) (Nc a))) := by
    apply pc_impI; apply ctx_iffI
    · apply ctx_notI
      exact ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_iffMPR (ctx_impE (ctx_lift hsub) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (ctx_mem List.mem_cons_self))
    · apply ctx_notI
      exact ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_iffMP (ctx_impE (ctx_lift hsub) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (ctx_mem List.mem_cons_self))
  have hui : ProvCB (Ic (Uc v (Nc a)) (Nc b)) := ui_of_ec_subst hvt (vac_neg hvb) hsub_neg
  unfold ExC
  apply pc_impI; apply ctx_notI
  exact ctx_notE (ctx_impE (ctx_lift hui) (ctx_mem List.mem_cons_self))
    (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem ec_to_chiEq {a b : Nat} (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    ProvCB (Ic (Ec a b) (chiEq a b)) := by
  unfold chiEq
  apply pc_impI
  refine ctx_andI ?_ ?_
  · exact uc_gen_ctx 1 (fun g hg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; exact vac_Ec a b 1 ha1.symm hb1.symm)
      (ctx_impE (ctx_lift (eq_mem_right a b 1)) (ctx_mem List.mem_cons_self))
  · exact uc_gen_ctx 1 (fun g hg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; exact vac_Ec a b 1 ha1.symm hb1.symm)
      (ctx_impE (ctx_lift (eq_mem_left a b 1)) (ctx_mem List.mem_cons_self))

private theorem vac_chiEq {a b v : Nat} (hv1 : v ≠ 1) (hva : v ≠ a) (hvb : v ≠ b) :
    Vac v (chiEq a b) := by
  unfold chiEq
  exact vac_and (vac_uc (vac_iff (vac_Mc 1 a v hv1 hva) (vac_Mc 1 b v hv1 hvb)))
    (vac_uc (vac_iff (vac_Mc a 1 v hva hv1) (vac_Mc b 1 v hvb hv1)))

private theorem vac_chiMem {a b v : Nat} (hv1 : v ≠ 1) (hv2 : v ≠ 2) (hv3 : v ≠ 3)
    (hva : v ≠ a) (hvb : v ≠ b) : Vac v (chiMem a b) := by
  unfold chiMem
  exact vac_ex (vac_ex (vac_and (vac_chiEq hv1 hva hv2)
    (vac_and (vac_chiEq hv1 hvb hv3) (vac_Mc 2 3 v hv2 hv3))))

private theorem chiEq_refl (a : Nat) : ProvCB (chiEq a a) := by
  unfold chiEq
  exact pc_andI (ProvCB.gen 1 (pc_iff_refl (Mc 1 a))) (ProvCB.gen 1 (pc_iff_refl (Mc a 1)))

private theorem chiEq_symm (a b : Nat) : ProvCB (Ic (chiEq a b) (chiEq b a)) := by
  unfold chiEq
  apply pc_impI
  have h1 : ProvCB (Ic (IffC (Mc 1 a) (Mc 1 b)) (IffC (Mc 1 b) (Mc 1 a))) :=
    pc_impI (ctx_iffI (ctx_iffMPR (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self))
      (ctx_iffMP (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self)))
  have h2 : ProvCB (Ic (IffC (Mc a 1) (Mc b 1)) (IffC (Mc b 1) (Mc a 1))) :=
    pc_impI (ctx_iffI (ctx_iffMPR (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self))
      (ctx_iffMP (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self)))
  exact ctx_andI
    (ctx_impE (ctx_lift (uc_imp 1 h1)) (ctx_andE1 (ctx_mem List.mem_cons_self)))
    (ctx_impE (ctx_lift (uc_imp 1 h2)) (ctx_andE2 (ctx_mem List.mem_cons_self)))

private theorem chiEq_trans (a b c : Nat) :
    ProvCB (Ic (chiEq a b) (Ic (chiEq b c) (chiEq a c))) := by
  apply pc_impI; apply ctx_impI
  have htr1 : ProvCB (Ic (IffC (Mc 1 a) (Mc 1 b)) (Ic (IffC (Mc 1 b) (Mc 1 c)) (IffC (Mc 1 a) (Mc 1 c)))) :=
    pc_impI (ctx_impI (ctx_iffI
      (ctx_iffMP (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_iffMP (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (ctx_mem List.mem_cons_self)))
      (ctx_iffMPR (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (ctx_iffMPR (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self)))))
  have htr2 : ProvCB (Ic (IffC (Mc a 1) (Mc b 1)) (Ic (IffC (Mc b 1) (Mc c 1)) (IffC (Mc a 1) (Mc c 1)))) :=
    pc_impI (ctx_impI (ctx_iffI
      (ctx_iffMP (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_iffMP (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (ctx_mem List.mem_cons_self)))
      (ctx_iffMPR (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (ctx_iffMPR (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self)))))
  have hL : ProvCtx [chiEq b c, chiEq a b] (Uc 1 (IffC (Mc 1 a) (Mc 1 c))) := by
    have h1 := ctx_andE1 (ctx_mem (Γ := [chiEq b c, chiEq a b]) (List.mem_cons_of_mem _ List.mem_cons_self))
    have h2 := ctx_andE1 (ctx_mem (Γ := [chiEq b c, chiEq a b]) List.mem_cons_self)
    have h1' := ctx_impE (ctx_lift (uc_imp 1 htr1)) h1
    exact ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h6 _ 1 _)) h2) h1'
  have hR : ProvCtx [chiEq b c, chiEq a b] (Uc 1 (IffC (Mc a 1) (Mc c 1))) := by
    have h1 := ctx_andE2 (ctx_mem (Γ := [chiEq b c, chiEq a b]) (List.mem_cons_of_mem _ List.mem_cons_self))
    have h2 := ctx_andE2 (ctx_mem (Γ := [chiEq b c, chiEq a b]) List.mem_cons_self)
    have h1' := ctx_impE (ctx_lift (uc_imp 1 htr2)) h1
    exact ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h6 _ 1 _)) h2) h1'
  exact ctx_andI hL hR

private theorem ex_imp_ctx (v : Nat) {Γ : List Nat} {a b : Nat}
    (hvac : ∀ g, g ∈ Γ → Vac v g) (hex : ProvCtx Γ (ExC v a)) (hbody : ProvCtx (a :: Γ) b) :
    ProvCtx Γ (ExC v b) := by
  have h1 : ProvCtx Γ (Uc v (Ic (Nc b) (Nc a))) :=
    uc_gen_ctx v hvac (ctx_impI (ctx_notI
      (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_impE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) (ctx_impI hbody))
          (ctx_mem List.mem_cons_self)))))
  unfold ExC at hex ⊢
  apply ctx_notI
  have h2 : ProvCtx (Uc v (Nc b) :: Γ) (Uc v (Nc a)) :=
    ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h6 (Nc a) v (Nc b))) (ctx_mem List.mem_cons_self))
      (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h1)
  exact ctx_notE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hex) h2

private theorem ec_subst_iff {t v a1 a2 b1 b2 : Nat}
    (h1 : ProvCB (Ic (Ec t v) (IffC a1 b1))) (h2 : ProvCB (Ic (Ec t v) (IffC a2 b2))) :
    ProvCB (Ic (Ec t v) (IffC (IffC a1 a2) (IffC b1 b2))) := by
  apply pc_impI; apply ctx_iffI
  · apply ctx_iffI
    · exact ctx_iffMP (ctx_impE (ctx_lift h2) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (ctx_iffMP (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
          (ctx_iffMPR (ctx_impE (ctx_lift h1) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            (ctx_mem List.mem_cons_self)))
    · exact ctx_iffMP (ctx_impE (ctx_lift h1) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (ctx_iffMPR (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
          (ctx_iffMPR (ctx_impE (ctx_lift h2) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            (ctx_mem List.mem_cons_self)))
  · apply ctx_iffI
    · exact ctx_iffMPR (ctx_impE (ctx_lift h2) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (ctx_iffMP (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
          (ctx_iffMP (ctx_impE (ctx_lift h1) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            (ctx_mem List.mem_cons_self)))
    · exact ctx_iffMPR (ctx_impE (ctx_lift h1) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (ctx_iffMPR (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
          (ctx_iffMP (ctx_impE (ctx_lift h2) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            (ctx_mem List.mem_cons_self)))

private theorem ex_elim_imp (v : Nat) {a c : Nat} (hvc : Vac v c) (h : ProvCB (Ic a c)) :
    ProvCB (Ic (ExC v a) c) := by
  have h1 : ProvCB (Ic (Nc c) (Nc a)) :=
    pc_impI (ctx_notI (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_impE (ctx_lift h) (ctx_mem List.mem_cons_self))))
  have h2 : ProvCB (Ic (Nc c) (Uc v (Nc a))) := pc_B_mp (vac_neg hvc) (uc_imp v h1)
  unfold ExC
  apply pc_impI; apply ctx_byContra
  exact ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    (ctx_impE (ctx_lift h2) (ctx_mem List.mem_cons_self))

private theorem mc_iff_chiMem {a b : Nat} (ha : a ≠ 1 ∧ a ≠ 2 ∧ a ≠ 3) (hb : b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3) :
    ProvCB (IffC (Mc a b) (chiMem a b)) := by
  apply pc_andI
  · apply pc_impI
    unfold chiMem
    refine ex_imp_ctx 2 (Γ := [Mc a b])
      (fun g hg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; exact vac_Mc a b 2 ha.2.1.symm hb.2.1.symm)
      (ctx_lift (ProvCB.ax_h5 a 2)) ?_
    refine ex_imp_ctx 3 (Γ := [Ec a 2, Mc a b])
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact vac_Ec a 2 3 ha.2.2.symm (by decide)
        · exact vac_Mc a b 3 ha.2.2.symm hb.2.2.symm)
      (ctx_lift (ProvCB.ax_h5 b 3)) ?_
    have heq1 : ProvCtx [Ec b 3, Ec a 2, Mc a b] (chiEq a 2) :=
      ctx_impE (ctx_lift (ec_to_chiEq ha.1 (by decide)))
        (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    have heq2 : ProvCtx [Ec b 3, Ec a 2, Mc a b] (chiEq b 3) :=
      ctx_impE (ctx_lift (ec_to_chiEq hb.1 (by decide)))
        (ctx_mem List.mem_cons_self)
    have hm2b : ProvCtx [Ec b 3, Ec a 2, Mc a b] (Mc 2 b) :=
      ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h3 a b 2))
        (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    have hm23 : ProvCtx [Ec b 3, Ec a 2, Mc a b] (Mc 2 3) :=
      ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h4 b 3 2))
        (ctx_mem List.mem_cons_self)) hm2b
    exact ctx_andI heq1 (ctx_andI heq2 hm23)
  · unfold chiMem
    refine ex_elim_imp 2 (vac_Mc a b 2 ha.2.1.symm hb.2.1.symm) ?_
    refine ex_elim_imp 3 (vac_Mc a b 3 ha.2.2.symm hb.2.2.symm) ?_
    apply pc_impI
    have heqa : ProvCtx [AndC (chiEq a 2) (AndC (chiEq b 3) (Mc 2 3))] (chiEq a 2) :=
      ctx_andE1 (ctx_mem List.mem_cons_self)
    have heqb : ProvCtx [AndC (chiEq a 2) (AndC (chiEq b 3) (Mc 2 3))] (chiEq b 3) :=
      ctx_andE1 (ctx_andE2 (ctx_mem List.mem_cons_self))
    have hm23 : ProvCtx [AndC (chiEq a 2) (AndC (chiEq b 3) (Mc 2 3))] (Mc 2 3) :=
      ctx_andE2 (ctx_andE2 (ctx_mem List.mem_cons_self))
    have hui1 : ProvCB (Ic (Uc 1 (IffC (Mc a 1) (Mc 2 1))) (IffC (Mc a 3) (Mc 2 3))) :=
      ui_of_ec_subst (v := 1) (t := 3) (by decide)
        (vac_iff (vac_Mc a 3 1 ha.1.symm (by decide)) (vac_Mc 2 3 1 (by decide) (by decide)))
        (ec_subst_iff (eq_mem_right 3 1 a) (eq_mem_right 3 1 2))
    have hma3 : ProvCtx [AndC (chiEq a 2) (AndC (chiEq b 3) (Mc 2 3))] (Mc a 3) :=
      ctx_iffMPR (ctx_impE (ctx_lift hui1) (ctx_andE2 heqa)) hm23
    have hui2 : ProvCB (Ic (Uc 1 (IffC (Mc 1 b) (Mc 1 3))) (IffC (Mc a b) (Mc a 3))) :=
      ui_of_ec_subst (v := 1) (t := a) ha.1.symm
        (vac_iff (vac_Mc a b 1 ha.1.symm hb.1.symm) (vac_Mc a 3 1 ha.1.symm (by decide)))
        (ec_subst_iff (eq_mem_left a 1 b) (eq_mem_left a 1 3))
    exact ctx_iffMPR (ctx_impE (ctx_lift hui2) (ctx_andE1 heqb)) hma3




/-! ### Section 3: `chi` Properties (`chi_vac`, `chi_ec_subst`, `chi_congr`, `chi_ui`) & `ND → ProvCB` -/

private abbrev NotRes (x : Nat) : Prop := x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3

private abbrev GoodEnv (env : List Nat) : Prop := ∀ x, x ∈ env → NotRes x

private theorem goodEnv_getD {env : List Nat} (h : GoodEnv env) (i : Nat) :
    NotRes (env.getD i 0) := by
  unfold List.getD
  cases hget : env[i]? with
  | none => exact ⟨by decide, by decide, by decide⟩
  | some x => exact h x (List.mem_of_getElem? hget)

private theorem firstFreshAux_ge : ∀ (fuel cur : Nat) (used : List Nat),
    cur ≤ firstFreshAux fuel cur used
  | 0, cur, _ => Nat.le_refl cur
  | fuel + 1, cur, used => by
    unfold firstFreshAux
    split
    · exact Nat.le_trans (Nat.le_succ cur) (firstFreshAux_ge fuel (cur + 1) used)
    · exact Nat.le_refl cur

private theorem firstFresh_ge (used : List Nat) : 10 ≤ firstFresh used :=
  firstFreshAux_ge (used.length + 1) 10 used

private theorem firstFresh_notRes (used : List Nat) : NotRes (firstFresh used) := by
  have h := firstFresh_ge used
  exact ⟨by omega, by omega, by omega⟩

private theorem firstFreshAux_not_mem : ∀ (fuel cur : Nat) (used : List Nat),
    (used.filter (fun x => cur ≤ x)).length < fuel →
    firstFreshAux fuel cur used ∉ used
  | 0, _, _, h => by omega
  | fuel + 1, cur, used, h => by
    unfold firstFreshAux
    split
    · rename_i hcont
      apply firstFreshAux_not_mem fuel (cur + 1) used
      have hmem : cur ∈ used := List.contains_iff_mem.mp hcont
      have hsub : (used.filter (fun x => cur + 1 ≤ x)).length + 1 ≤
          (used.filter (fun x => cur ≤ x)).length := by
        clear h hcont
        induction used with
        | nil => cases hmem
        | cons y ys ih =>
          simp only [List.filter_cons]
          cases hmem with
          | head =>
            have h1 : decide (cur + 1 ≤ cur) = false := decide_eq_false (by omega)
            have h2 : decide (cur ≤ cur) = true := decide_eq_true (Nat.le_refl cur)
            rw [h1, h2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have hmono : ∀ (l : List Nat), (l.filter (fun x => cur + 1 ≤ x)).length ≤
                (l.filter (fun x => cur ≤ x)).length := by
              intro l
              induction l with
              | nil => exact Nat.le_refl 0
              | cons z zs ihz =>
                simp only [List.filter_cons]
                by_cases hz : cur + 1 ≤ z
                · have hz' : cur ≤ z := by omega
                  simp [hz, hz']; omega
                · by_cases hz' : cur ≤ z
                  · simp [hz, hz']; omega
                  · simp [hz, hz']; omega
            have := hmono ys; omega
          | tail _ hmem' =>
            have ih' := ih hmem'
            by_cases hy : cur + 1 ≤ y
            · have hy' : cur ≤ y := by omega
              simp [hy, hy']; omega
            · by_cases hy' : cur ≤ y
              · simp [hy, hy']; omega
              · simp [hy, hy']; omega
      omega
    · rename_i hcont
      intro hmem
      exact hcont (List.contains_iff_mem.mpr hmem)

private theorem firstFresh_not_mem (used : List Nat) : firstFresh used ∉ used := by
  apply firstFreshAux_not_mem
  have hle : (used.filter (fun x => 10 ≤ x)).length ≤ used.length := List.length_filter_le _ _
  omega

private theorem mem_liveLabels_of_free {env : List Nat} {f : Formula} {i : Nat}
    (hi : i < env.length) (hf : freeIn i f = true) :
    env.getD i 0 ∈ liveLabels env f := by
  unfold liveLabels
  rw [List.mem_filterMap]
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  simp [hf]

private theorem firstFresh_ne_free {env : List Nat} {f : Formula} {i : Nat}
    (hf : freeIn i f = true) : env.getD i 0 ≠ firstFresh (liveLabels env f) := by
  by_cases hi : i < env.length
  · intro heq
    have hmem : env.getD i 0 ∈ liveLabels env f := mem_liveLabels_of_free hi hf
    rw [heq] at hmem
    exact firstFresh_not_mem _ hmem
  · have hget : env.getD i 0 = 0 := by
      unfold List.getD
      have hnone : env[i]? = none := List.getElem?_eq_none (by omega)
      rw [hnone]; rfl
    have hge := firstFresh_ge (liveLabels env f)
    omega

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private theorem le_listMax {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

private theorem getD_le_listMax (env : List Nat) (i : Nat) : env.getD i 0 ≤ listMax env := by
  unfold List.getD
  cases hget : env[i]? with
  | none => exact Nat.zero_le _
  | some x => exact le_listMax (List.mem_of_getElem? hget)

private theorem ec_subst_ic {x y a1 a2 b1 b2 : Nat}
    (h1 : ProvCB (Ic (Ec x y) (IffC a1 b1))) (h2 : ProvCB (Ic (Ec x y) (IffC a2 b2))) :
    ProvCB (Ic (Ec x y) (IffC (Ic a1 a2) (Ic b1 b2))) := by
  apply pc_impI; apply ctx_iffI
  · apply ctx_impI
    exact ctx_iffMP (ctx_impE (ctx_lift h2) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_iffMPR (ctx_impE (ctx_lift h1) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (ctx_mem List.mem_cons_self)))
  · apply ctx_impI
    exact ctx_iffMPR (ctx_impE (ctx_lift h2) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_iffMP (ctx_impE (ctx_lift h1) (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (ctx_mem List.mem_cons_self)))

private theorem ec_subst_nc {x y a b : Nat}
    (h : ProvCB (Ic (Ec x y) (IffC a b))) : ProvCB (Ic (Ec x y) (IffC (Nc a) (Nc b))) :=
  ec_subst_ic h (ProvCB.mp (pc_K _ _) (pc_iff_refl 1))

private theorem ec_subst_and {x y a1 a2 b1 b2 : Nat}
    (h1 : ProvCB (Ic (Ec x y) (IffC a1 b1))) (h2 : ProvCB (Ic (Ec x y) (IffC a2 b2))) :
    ProvCB (Ic (Ec x y) (IffC (AndC a1 a2) (AndC b1 b2))) :=
  ec_subst_nc (ec_subst_ic h1 (ec_subst_nc h2))

private theorem ec_subst_or {x y a1 a2 b1 b2 : Nat}
    (h1 : ProvCB (Ic (Ec x y) (IffC a1 b1))) (h2 : ProvCB (Ic (Ec x y) (IffC a2 b2))) :
    ProvCB (Ic (Ec x y) (IffC (OrC a1 a2) (OrC b1 b2))) :=
  ec_subst_ic (ec_subst_nc h1) h2

private theorem ec_subst_uc {x y v a b : Nat} (hvx : v ≠ x) (hvy : v ≠ y)
    (h : ProvCB (Ic (Ec x y) (IffC a b))) :
    ProvCB (Ic (Ec x y) (IffC (Uc v a) (Uc v b))) := by
  have h1 : ProvCB (Ic (Ec x y) (Uc v (IffC a b))) :=
    uc_gen_ctx v (Γ := [Ec x y]) (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
      exact vac_Ec x y v hvx hvy) h
  have h2 : ProvCB (Ic (Uc v (IffC a b)) (IffC (Uc v a) (Uc v b))) := by
    apply pc_impI; apply ctx_iffI
    · have hmp : ProvCB (Ic (IffC a b) (Ic a b)) := pc_impI (ctx_andE1 (ctx_mem List.mem_cons_self))
      have hu : ProvCtx [Uc v a, Uc v (IffC a b)] (Uc v (Ic a b)) :=
        ctx_impE (ctx_lift (uc_imp v hmp)) (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h6 b v a)) (ctx_mem List.mem_cons_self)) hu
    · have hmpr : ProvCB (Ic (IffC a b) (Ic b a)) := pc_impI (ctx_andE2 (ctx_mem List.mem_cons_self))
      have hu : ProvCtx [Uc v b, Uc v (IffC a b)] (Uc v (Ic b a)) :=
        ctx_impE (ctx_lift (uc_imp v hmpr)) (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      exact ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h6 a v b)) (ctx_mem List.mem_cons_self)) hu
  exact pc_B_mp h1 h2

private theorem ec_subst_ex {x y v a b : Nat} (hvx : v ≠ x) (hvy : v ≠ y)
    (h : ProvCB (Ic (Ec x y) (IffC a b))) :
    ProvCB (Ic (Ec x y) (IffC (ExC v a) (ExC v b))) :=
  ec_subst_nc (ec_subst_uc hvx hvy (ec_subst_nc h))

private theorem ec_subst_mc {x y a1 b1 a2 b2 : Nat}
    (ha : a1 = a2 ∨ (a1 = x ∧ a2 = y)) (hb : b1 = b2 ∨ (b1 = x ∧ b2 = y)) :
    ProvCB (Ic (Ec x y) (IffC (Mc a1 b1) (Mc a2 b2))) := by
  rcases ha with ha_eq | ⟨ha1, ha2⟩
  · rw [ha_eq]
    rcases hb with hb_eq | ⟨hb1, hb2⟩
    · rw [hb_eq]; exact ProvCB.mp (pc_K _ _) (pc_iff_refl (Mc a2 b2))
    · rw [hb1, hb2]; exact eq_mem_right x y a2
  · rw [ha1, ha2]
    rcases hb with hb_eq | ⟨hb1, hb2⟩
    · rw [hb_eq]; exact eq_mem_left x y b2
    · rw [hb1, hb2]
      apply pc_impI
      have h1 : ProvCtx [Ec x y] (IffC (Mc x x) (Mc y x)) :=
        ctx_impE (ctx_lift (eq_mem_left x y x)) (ctx_mem List.mem_cons_self)
      have h2 : ProvCtx [Ec x y] (IffC (Mc y x) (Mc y y)) :=
        ctx_impE (ctx_lift (eq_mem_right x y y)) (ctx_mem List.mem_cons_self)
      exact ctx_iffI
        (ctx_iffMP (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
          (ctx_iffMP (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h1) (ctx_mem List.mem_cons_self)))
        (ctx_iffMPR (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h1)
          (ctx_iffMPR (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2) (ctx_mem List.mem_cons_self)))

private theorem ec_subst_chiEq {x y a1 b1 a2 b2 : Nat}
    (hx : x ≠ 1) (hy : y ≠ 1)
    (ha : a1 = a2 ∨ (a1 = x ∧ a2 = y)) (hb : b1 = b2 ∨ (b1 = x ∧ b2 = y)) :
    ProvCB (Ic (Ec x y) (IffC (chiEq a1 b1) (chiEq a2 b2))) := by
  unfold chiEq
  exact ec_subst_and
    (ec_subst_uc hx.symm hy.symm (ec_subst_iff (ec_subst_mc (Or.inl rfl) ha) (ec_subst_mc (Or.inl rfl) hb)))
    (ec_subst_uc hx.symm hy.symm (ec_subst_iff (ec_subst_mc ha (Or.inl rfl)) (ec_subst_mc hb (Or.inl rfl))))

private theorem ec_subst_chiMem {x y a1 b1 a2 b2 : Nat}
    (hx : NotRes x) (hy : NotRes y)
    (ha : a1 = a2 ∨ (a1 = x ∧ a2 = y)) (hb : b1 = b2 ∨ (b1 = x ∧ b2 = y)) :
    ProvCB (Ic (Ec x y) (IffC (chiMem a1 b1) (chiMem a2 b2))) := by
  unfold chiMem
  exact ec_subst_ex hx.2.1.symm hy.2.1.symm
    (ec_subst_ex hx.2.2.symm hy.2.2.symm
      (ec_subst_and (ec_subst_chiEq hx.1 hy.1 ha (Or.inl rfl))
        (ec_subst_and (ec_subst_chiEq hx.1 hy.1 hb (Or.inl rfl))
          (ProvCB.mp (pc_K _ _) (pc_iff_refl (Mc 2 3))))))

private theorem iff_congr_ic {a1 a2 b1 b2 : Nat}
    (h1 : ProvCB (IffC a1 b1)) (h2 : ProvCB (IffC a2 b2)) :
    ProvCB (IffC (Ic a1 a2) (Ic b1 b2)) :=
  pc_iffI
    (ctx_impI (ctx_iffMP (ctx_lift h2) (ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_iffMPR (ctx_lift h1) (ctx_mem List.mem_cons_self)))))
    (ctx_impI (ctx_iffMPR (ctx_lift h2) (ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_iffMP (ctx_lift h1) (ctx_mem List.mem_cons_self)))))

private theorem iff_congr_nc {a b : Nat} (h : ProvCB (IffC a b)) : ProvCB (IffC (Nc a) (Nc b)) :=
  iff_congr_ic h (pc_iff_refl 1)

private theorem iff_congr_and {a1 a2 b1 b2 : Nat}
    (h1 : ProvCB (IffC a1 b1)) (h2 : ProvCB (IffC a2 b2)) :
    ProvCB (IffC (AndC a1 a2) (AndC b1 b2)) :=
  iff_congr_nc (iff_congr_ic h1 (iff_congr_nc h2))

private theorem iff_congr_or {a1 a2 b1 b2 : Nat}
    (h1 : ProvCB (IffC a1 b1)) (h2 : ProvCB (IffC a2 b2)) :
    ProvCB (IffC (OrC a1 a2) (OrC b1 b2)) :=
  iff_congr_ic (iff_congr_nc h1) h2

private theorem chi_vac_and_ec : ∀ (φ : Formula),
    (∀ (env : List Nat) (w : Nat), GoodEnv env → NotRes w →
      (∀ i, freeIn i φ = true → env.getD i 0 ≠ w) → Vac w (chi env φ)) ∧
    (∀ (env1 env2 : List Nat) (x y : Nat), GoodEnv env1 → GoodEnv env2 → NotRes x → NotRes y →
      (∀ i, freeIn i φ = true → env1.getD i 0 = env2.getD i 0 ∨ (env1.getD i 0 = x ∧ env2.getD i 0 = y)) →
      ProvCB (Ic (Ec x y) (IffC (chi env1 φ) (chi env2 φ))))
  | .bot =>
    ⟨fun _ w _ _ _ => vac_1 w,
     fun _ _ x y _ _ _ _ _ => ProvCB.mp (pc_K _ _) (pc_iff_refl 1)⟩
  | .mem i j =>
    ⟨fun env w hge hw hfree =>
      vac_chiMem hw.1 hw.2.1 hw.2.2
        (hfree i (by simp [freeIn])).symm (hfree j (by simp [freeIn])).symm,
     fun env1 env2 x y _ _ hx hy hdiff =>
      ec_subst_chiMem hx hy
        (hdiff i (by simp [freeIn])) (hdiff j (by simp [freeIn]))⟩
  | .eq i j =>
    ⟨fun env w hge hw hfree =>
      vac_chiEq hw.1 (hfree i (by simp [freeIn])).symm (hfree j (by simp [freeIn])).symm,
     fun env1 env2 x y _ _ hx hy hdiff =>
      ec_subst_chiEq hx.1 hy.1
        (hdiff i (by simp [freeIn])) (hdiff j (by simp [freeIn]))⟩
  | .and a b =>
    let ⟨hva, hea⟩ := chi_vac_and_ec a
    let ⟨hvb, heb⟩ := chi_vac_and_ec b
    ⟨fun env w hge hw hfree =>
      vac_and (hva env w hge hw (fun i hi => hfree i (by simp [freeIn, hi])))
        (hvb env w hge hw (fun i hi => hfree i (by simp [freeIn, hi]))),
     fun env1 env2 x y hg1 hg2 hx hy hdiff =>
      ec_subst_and
        (hea env1 env2 x y hg1 hg2 hx hy (fun i hi => hdiff i (by simp [freeIn, hi])))
        (heb env1 env2 x y hg1 hg2 hx hy (fun i hi => hdiff i (by simp [freeIn, hi])))⟩
  | .or a b =>
    let ⟨hva, hea⟩ := chi_vac_and_ec a
    let ⟨hvb, heb⟩ := chi_vac_and_ec b
    ⟨fun env w hge hw hfree =>
      vac_or (hva env w hge hw (fun i hi => hfree i (by simp [freeIn, hi])))
        (hvb env w hge hw (fun i hi => hfree i (by simp [freeIn, hi]))),
     fun env1 env2 x y hg1 hg2 hx hy hdiff =>
      ec_subst_or
        (hea env1 env2 x y hg1 hg2 hx hy (fun i hi => hdiff i (by simp [freeIn, hi])))
        (heb env1 env2 x y hg1 hg2 hx hy (fun i hi => hdiff i (by simp [freeIn, hi])))⟩
  | .imp a b =>
    let ⟨hva, hea⟩ := chi_vac_and_ec a
    let ⟨hvb, heb⟩ := chi_vac_and_ec b
    ⟨fun env w hge hw hfree =>
      vac_ic (hva env w hge hw (fun i hi => hfree i (by simp [freeIn, hi])))
        (hvb env w hge hw (fun i hi => hfree i (by simp [freeIn, hi]))),
     fun env1 env2 x y hg1 hg2 hx hy hdiff =>
      ec_subst_ic
        (hea env1 env2 x y hg1 hg2 hx hy (fun i hi => hdiff i (by simp [freeIn, hi])))
        (heb env1 env2 x y hg1 hg2 hx hy (fun i hi => hdiff i (by simp [freeIn, hi])))⟩
  | .all a =>
    let ⟨hva, hea⟩ := chi_vac_and_ec a
    have alpha_a : ∀ (env : List Nat) (v1 v2 : Nat), GoodEnv env → NotRes v1 → NotRes v2 →
        (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v1) →
        (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v2) →
        ProvCB (IffC (Uc v1 (chi (v1 :: env) a)) (Uc v2 (chi (v2 :: env) a))) := by
      intro env v1 v2 hge hv1 hv2 hf1 hf2
      have hge1 : GoodEnv (v1 :: env) := fun z hz => by cases hz with | head => exact hv1 | tail _ hz' => exact hge z hz'
      have hge2 : GoodEnv (v2 :: env) := fun z hz => by cases hz with | head => exact hv2 | tail _ hz' => exact hge z hz'
      by_cases heq : v1 = v2
      · subst heq; exact pc_iff_refl _
      · have hdir : ∀ (u1 u2 : Nat), NotRes u1 → NotRes u2 → u1 ≠ u2 →
            (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ u1) →
            (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ u2) →
            ProvCB (Ic (Uc u1 (chi (u1 :: env) a)) (Uc u2 (chi (u2 :: env) a))) := by
          intro u1 u2 hu1 hu2 hne hfu1 hfu2
          have hgu1 : GoodEnv (u1 :: env) := fun z hz => by cases hz with | head => exact hu1 | tail _ hz' => exact hge z hz'
          have hgu2 : GoodEnv (u2 :: env) := fun z hz => by cases hz with | head => exact hu2 | tail _ hz' => exact hge z hz'
          have hvac_u2 : Vac u2 (Uc u1 (chi (u1 :: env) a)) :=
            vac_uc (hva (u1 :: env) u2 hgu1 hu2 (fun i hi => by
              cases i with
              | zero => exact hne
              | succ k => exact hfu2 k hi))
          have hvac_u1 : Vac u1 (chi (u2 :: env) a) :=
            hva (u2 :: env) u1 hgu2 hu1 (fun i hi => by
              cases i with
              | zero => exact hne.symm
              | succ k => exact hfu1 k hi)
          have hsub : ProvCB (Ic (Ec u2 u1) (IffC (chi (u2 :: env) a) (chi (u1 :: env) a))) :=
            hea (u2 :: env) (u1 :: env) u2 u1 hgu2 hgu1 hu2 hu1 (fun i _ => by
              cases i with
              | zero => exact Or.inr ⟨rfl, rfl⟩
              | succ k => exact Or.inl rfl)
          have hui : ProvCB (Ic (Uc u1 (chi (u1 :: env) a)) (chi (u2 :: env) a)) :=
            ui_of_ec_subst hne hvac_u1 hsub
          exact uc_gen_ctx u2 (Γ := [Uc u1 (chi (u1 :: env) a)])
            (fun g hg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; exact hvac_u2)
            hui
        exact pc_andI (hdir v1 v2 hv1 hv2 heq hf1 hf2) (hdir v2 v1 hv2 hv1 (Ne.symm heq) hf2 hf1)
    ⟨fun env w hge hw hfree => by
      simp only [chi]
      let v := firstFresh (liveLabels env (.all a))
      have hv : NotRes v := firstFresh_notRes _
      have hfv : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v :=
        fun i hi => firstFresh_ne_free (f := .all a) hi
      by_cases hwv : w = v
      · rw [hwv]
        change Vac v (Uc v (chi (v :: env) a))
        let u := max v (listMax env) + 10
        have hu : NotRes u := ⟨by omega, by omega, by omega⟩
        have hfu : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ u := fun i _ => by
          have := getD_le_listMax env i; omega
        have hiff := alpha_a env v u hge hv hu hfv hfu
        have hgu : GoodEnv (u :: env) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hge z hz'
        have hvu : Vac v (Uc u (chi (u :: env) a)) :=
          vac_uc (hva (u :: env) v hgu hv (fun i hi => by
            cases i with
            | zero => dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
            | succ k => exact hwv ▸ hfree k hi))
        exact vac_of_iff (pc_iff_symm hiff) hvu
      · change Vac w (Uc v (chi (v :: env) a))
        have hgv : GoodEnv (v :: env) := fun z hz => by cases hz with | head => exact hv | tail _ hz' => exact hge z hz'
        exact vac_uc (hva (v :: env) w hgv hw (fun i hi => by
          cases i with
          | zero => dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact Ne.symm hwv
          | succ k => exact hfree k hi)),
     fun env1 env2 x y hg1 hg2 hx hy hdiff => by
      simp only [chi]
      let v1 := firstFresh (liveLabels env1 (.all a))
      let v2 := firstFresh (liveLabels env2 (.all a))
      let u := max (max x y) (max (listMax env1) (listMax env2)) + 10
      have hu : NotRes u := ⟨by omega, by omega, by omega⟩
      have hv1 : NotRes v1 := firstFresh_notRes _
      have hv2 : NotRes v2 := firstFresh_notRes _
      have hfv1 : ∀ i, freeIn (i + 1) a = true → env1.getD i 0 ≠ v1 :=
        fun i hi => firstFresh_ne_free (f := .all a) hi
      have hfv2 : ∀ i, freeIn (i + 1) a = true → env2.getD i 0 ≠ v2 :=
        fun i hi => firstFresh_ne_free (f := .all a) hi
      have hfu1 : ∀ i, freeIn (i + 1) a = true → env1.getD i 0 ≠ u := fun i _ => by
        have := getD_le_listMax env1 i; omega
      have hfu2 : ∀ i, freeIn (i + 1) a = true → env2.getD i 0 ≠ u := fun i _ => by
        have := getD_le_listMax env2 i; omega
      have ha1 := alpha_a env1 v1 u hg1 hv1 hu hfv1 hfu1
      have ha2 := alpha_a env2 v2 u hg2 hv2 hu hfv2 hfu2
      have hgu1 : GoodEnv (u :: env1) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hg1 z hz'
      have hgu2 : GoodEnv (u :: env2) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hg2 z hz'
      have hmid : ProvCB (Ic (Ec x y) (IffC (Uc u (chi (u :: env1) a)) (Uc u (chi (u :: env2) a)))) :=
        ec_subst_uc (by omega) (by omega)
          (hea (u :: env1) (u :: env2) x y hgu1 hgu2 hx hy (fun i hi => by
            cases i with
            | zero => exact Or.inl rfl
            | succ k => exact hdiff k hi))
      apply pc_impI
      have hm : ProvCtx [Ec x y] (IffC (Uc u (chi (u :: env1) a)) (Uc u (chi (u :: env2) a))) :=
        ctx_impE (ctx_lift hmid) (ctx_mem List.mem_cons_self)
      exact ctx_iffI
        (ctx_iffMPR (ctx_lift ha2) (ctx_iffMP (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hm)
          (ctx_iffMP (ctx_lift ha1) (ctx_mem List.mem_cons_self))))
        (ctx_iffMPR (ctx_lift ha1) (ctx_iffMPR (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hm)
          (ctx_iffMP (ctx_lift ha2) (ctx_mem List.mem_cons_self))))⟩
  | .ex a =>
    let ⟨hva, hea⟩ := chi_vac_and_ec a
    have alpha_ex : ∀ (env : List Nat) (v1 v2 : Nat), GoodEnv env → NotRes v1 → NotRes v2 →
        (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v1) →
        (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v2) →
        ProvCB (IffC (ExC v1 (chi (v1 :: env) a)) (ExC v2 (chi (v2 :: env) a))) := by
      intro env v1 v2 hge hv1 hv2 hf1 hf2
      by_cases heq : v1 = v2
      · subst heq; exact pc_iff_refl _
      · have hdir : ∀ (u1 u2 : Nat), NotRes u1 → NotRes u2 → u1 ≠ u2 →
            (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ u1) →
            (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ u2) →
            ProvCB (Ic (ExC u1 (chi (u1 :: env) a)) (ExC u2 (chi (u2 :: env) a))) := by
          intro u1 u2 hu1 hu2 hne hfu1 hfu2
          have hgu1 : GoodEnv (u1 :: env) := fun z hz => by cases hz with | head => exact hu1 | tail _ hz' => exact hge z hz'
          have hgu2 : GoodEnv (u2 :: env) := fun z hz => by cases hz with | head => exact hu2 | tail _ hz' => exact hge z hz'
          have hvac_u1_ex : Vac u1 (ExC u2 (chi (u2 :: env) a)) :=
            vac_ex (hva (u2 :: env) u1 hgu2 hu1 (fun i hi => by
              cases i with
              | zero => exact hne.symm
              | succ k => exact hfu1 k hi))
          have hvac_u2 : Vac u2 (chi (u1 :: env) a) :=
            hva (u1 :: env) u2 hgu1 hu2 (fun i hi => by
              cases i with
              | zero => exact hne
              | succ k => exact hfu2 k hi)
          have hsub : ProvCB (Ic (Ec u1 u2) (IffC (chi (u1 :: env) a) (chi (u2 :: env) a))) :=
            hea (u1 :: env) (u2 :: env) u1 u2 hgu1 hgu2 hu1 hu2 (fun i _ => by
              cases i with
              | zero => exact Or.inr ⟨rfl, rfl⟩
              | succ k => exact Or.inl rfl)
          exact ex_elim_imp u1 hvac_u1_ex (ex_intro_of_ec_subst hne.symm hvac_u2 hsub)
        exact pc_andI (hdir v1 v2 hv1 hv2 heq hf1 hf2) (hdir v2 v1 hv2 hv1 (Ne.symm heq) hf2 hf1)
    ⟨fun env w hge hw hfree => by
      simp only [chi]
      let v := firstFresh (liveLabels env (.ex a))
      have hv : NotRes v := firstFresh_notRes _
      have hfv : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v :=
        fun i hi => firstFresh_ne_free (f := .ex a) hi
      by_cases hwv : w = v
      · rw [hwv]
        change Vac v (ExC v (chi (v :: env) a))
        let u := max v (listMax env) + 10
        have hu : NotRes u := ⟨by omega, by omega, by omega⟩
        have hfu : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ u := fun i _ => by
          have := getD_le_listMax env i; omega
        have hiff := alpha_ex env v u hge hv hu hfv hfu
        have hgu : GoodEnv (u :: env) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hge z hz'
        have hvu : Vac v (ExC u (chi (u :: env) a)) :=
          vac_ex (hva (u :: env) v hgu hv (fun i hi => by
            cases i with
            | zero => dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
            | succ k => exact hwv ▸ hfree k hi))
        exact vac_of_iff (pc_iff_symm hiff) hvu
      · change Vac w (ExC v (chi (v :: env) a))
        have hgv : GoodEnv (v :: env) := fun z hz => by cases hz with | head => exact hv | tail _ hz' => exact hge z hz'
        exact vac_ex (hva (v :: env) w hgv hw (fun i hi => by
          cases i with
          | zero => dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact Ne.symm hwv
          | succ k => exact hfree k hi)),
     fun env1 env2 x y hg1 hg2 hx hy hdiff => by
      simp only [chi]
      let v1 := firstFresh (liveLabels env1 (.ex a))
      let v2 := firstFresh (liveLabels env2 (.ex a))
      let u := max (max x y) (max (listMax env1) (listMax env2)) + 10
      have hu : NotRes u := ⟨by omega, by omega, by omega⟩
      have hv1 : NotRes v1 := firstFresh_notRes _
      have hv2 : NotRes v2 := firstFresh_notRes _
      have hfv1 : ∀ i, freeIn (i + 1) a = true → env1.getD i 0 ≠ v1 :=
        fun i hi => firstFresh_ne_free (f := .ex a) hi
      have hfv2 : ∀ i, freeIn (i + 1) a = true → env2.getD i 0 ≠ v2 :=
        fun i hi => firstFresh_ne_free (f := .ex a) hi
      have hfu1 : ∀ i, freeIn (i + 1) a = true → env1.getD i 0 ≠ u := fun i _ => by
        have := getD_le_listMax env1 i; omega
      have hfu2 : ∀ i, freeIn (i + 1) a = true → env2.getD i 0 ≠ u := fun i _ => by
        have := getD_le_listMax env2 i; omega
      have ha1 := alpha_ex env1 v1 u hg1 hv1 hu hfv1 hfu1
      have ha2 := alpha_ex env2 v2 u hg2 hv2 hu hfv2 hfu2
      have hgu1 : GoodEnv (u :: env1) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hg1 z hz'
      have hgu2 : GoodEnv (u :: env2) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hg2 z hz'
      have hmid : ProvCB (Ic (Ec x y) (IffC (ExC u (chi (u :: env1) a)) (ExC u (chi (u :: env2) a)))) :=
        ec_subst_ex (by omega) (by omega)
          (hea (u :: env1) (u :: env2) x y hgu1 hgu2 hx hy (fun i hi => by
            cases i with
            | zero => exact Or.inl rfl
            | succ k => exact hdiff k hi))
      apply pc_impI
      have hm : ProvCtx [Ec x y] (IffC (ExC u (chi (u :: env1) a)) (ExC u (chi (u :: env2) a))) :=
        ctx_impE (ctx_lift hmid) (ctx_mem List.mem_cons_self)
      exact ctx_iffI
        (ctx_iffMPR (ctx_lift ha2) (ctx_iffMP (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hm)
          (ctx_iffMP (ctx_lift ha1) (ctx_mem List.mem_cons_self))))
        (ctx_iffMPR (ctx_lift ha1) (ctx_iffMPR (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hm)
          (ctx_iffMP (ctx_lift ha2) (ctx_mem List.mem_cons_self))))⟩

private theorem chi_vac {φ : Formula} {env : List Nat} {w : Nat}
    (hge : GoodEnv env) (hw : NotRes w) (hfree : ∀ i, freeIn i φ = true → env.getD i 0 ≠ w) :
    Vac w (chi env φ) :=
  (chi_vac_and_ec φ).1 env w hge hw hfree

private theorem chi_ec_subst {φ : Formula} {env1 env2 : List Nat} {x y : Nat}
    (hg1 : GoodEnv env1) (hg2 : GoodEnv env2) (hx : NotRes x) (hy : NotRes y)
    (hdiff : ∀ i, freeIn i φ = true → env1.getD i 0 = env2.getD i 0 ∨ (env1.getD i 0 = x ∧ env2.getD i 0 = y)) :
    ProvCB (Ic (Ec x y) (IffC (chi env1 φ) (chi env2 φ))) :=
  (chi_vac_and_ec φ).2 env1 env2 x y hg1 hg2 hx hy hdiff

private theorem chi_alpha_all {a : Formula} {env : List Nat} {v1 v2 : Nat}
    (hge : GoodEnv env) (hv1 : NotRes v1) (hv2 : NotRes v2)
    (hf1 : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v1)
    (hf2 : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v2) :
    ProvCB (IffC (Uc v1 (chi (v1 :: env) a)) (Uc v2 (chi (v2 :: env) a))) := by
  by_cases heq : v1 = v2
  · subst heq; exact pc_iff_refl _
  · have hdir : ∀ (u1 u2 : Nat), NotRes u1 → NotRes u2 → u1 ≠ u2 →
        (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ u1) →
        (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ u2) →
        ProvCB (Ic (Uc u1 (chi (u1 :: env) a)) (Uc u2 (chi (u2 :: env) a))) := by
      intro u1 u2 hu1 hu2 hne hfu1 hfu2
      have hgu1 : GoodEnv (u1 :: env) := fun z hz => by cases hz with | head => exact hu1 | tail _ hz' => exact hge z hz'
      have hgu2 : GoodEnv (u2 :: env) := fun z hz => by cases hz with | head => exact hu2 | tail _ hz' => exact hge z hz'
      have hvac_u2 : Vac u2 (Uc u1 (chi (u1 :: env) a)) :=
        vac_uc (chi_vac hgu1 hu2 (fun i hi => by cases i with | zero => exact hne | succ k => exact hfu2 k hi))
      have hvac_u1 : Vac u1 (chi (u2 :: env) a) :=
        chi_vac hgu2 hu1 (fun i hi => by cases i with | zero => exact hne.symm | succ k => exact hfu1 k hi)
      have hsub := chi_ec_subst (φ := a) hgu2 hgu1 hu2 hu1 (fun i _ => by
        cases i with | zero => exact Or.inr ⟨rfl, rfl⟩ | succ k => exact Or.inl rfl)
      exact uc_gen_ctx u2 (Γ := [Uc u1 (chi (u1 :: env) a)])
        (fun g hg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; exact hvac_u2)
        (ui_of_ec_subst hne hvac_u1 hsub)
    exact pc_andI (hdir v1 v2 hv1 hv2 heq hf1 hf2) (hdir v2 v1 hv2 hv1 (Ne.symm heq) hf2 hf1)

private theorem chi_alpha_ex {a : Formula} {env : List Nat} {v1 v2 : Nat}
    (hge : GoodEnv env) (hv1 : NotRes v1) (hv2 : NotRes v2)
    (hf1 : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v1)
    (hf2 : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v2) :
    ProvCB (IffC (ExC v1 (chi (v1 :: env) a)) (ExC v2 (chi (v2 :: env) a))) := by
  by_cases heq : v1 = v2
  · subst heq; exact pc_iff_refl _
  · have hdir : ∀ (u1 u2 : Nat), NotRes u1 → NotRes u2 → u1 ≠ u2 →
        (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ u1) →
        (∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ u2) →
        ProvCB (Ic (ExC u1 (chi (u1 :: env) a)) (ExC u2 (chi (u2 :: env) a))) := by
      intro u1 u2 hu1 hu2 hne hfu1 hfu2
      have hgu1 : GoodEnv (u1 :: env) := fun z hz => by cases hz with | head => exact hu1 | tail _ hz' => exact hge z hz'
      have hgu2 : GoodEnv (u2 :: env) := fun z hz => by cases hz with | head => exact hu2 | tail _ hz' => exact hge z hz'
      have hvac_u1_ex : Vac u1 (ExC u2 (chi (u2 :: env) a)) :=
        vac_ex (chi_vac hgu2 hu1 (fun i hi => by cases i with | zero => exact hne.symm | succ k => exact hfu1 k hi))
      have hvac_u2 : Vac u2 (chi (u1 :: env) a) :=
        chi_vac hgu1 hu2 (fun i hi => by cases i with | zero => exact hne | succ k => exact hfu2 k hi)
      have hsub := chi_ec_subst (φ := a) hgu1 hgu2 hu1 hu2 (fun i _ => by
        cases i with | zero => exact Or.inr ⟨rfl, rfl⟩ | succ k => exact Or.inl rfl)
      exact ex_elim_imp u1 hvac_u1_ex (ex_intro_of_ec_subst hne.symm hvac_u2 hsub)
    exact pc_andI (hdir v1 v2 hv1 hv2 heq hf1 hf2) (hdir v2 v1 hv2 hv1 (Ne.symm heq) hf2 hf1)

private theorem freeIn_rename : ∀ (φ : Formula) (σ : Nat → Nat) (k : Nat),
    freeIn k (rename σ φ) = true → ∃ i, freeIn i φ = true ∧ σ i = k
  | .bot, _, _, h => by simp [rename, freeIn] at h
  | .mem a b, σ, k, h => by
    simp only [rename, freeIn, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact ⟨a, by simp [freeIn], rfl⟩
    · exact ⟨b, by simp [freeIn], rfl⟩
  | .eq a b, σ, k, h => by
    simp only [rename, freeIn, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact ⟨a, by simp [freeIn], rfl⟩
    · exact ⟨b, by simp [freeIn], rfl⟩
  | .and a b, σ, k, h => by
    simp only [rename, freeIn, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨i, hi, heq⟩ := freeIn_rename a σ k ha; exact ⟨i, by simp [freeIn, hi], heq⟩
    · obtain ⟨i, hi, heq⟩ := freeIn_rename b σ k hb; exact ⟨i, by simp [freeIn, hi], heq⟩
  | .or a b, σ, k, h => by
    simp only [rename, freeIn, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨i, hi, heq⟩ := freeIn_rename a σ k ha; exact ⟨i, by simp [freeIn, hi], heq⟩
    · obtain ⟨i, hi, heq⟩ := freeIn_rename b σ k hb; exact ⟨i, by simp [freeIn, hi], heq⟩
  | .imp a b, σ, k, h => by
    simp only [rename, freeIn, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨i, hi, heq⟩ := freeIn_rename a σ k ha; exact ⟨i, by simp [freeIn, hi], heq⟩
    · obtain ⟨i, hi, heq⟩ := freeIn_rename b σ k hb; exact ⟨i, by simp [freeIn, hi], heq⟩
  | .all a, σ, k, h => by
    simp only [rename, freeIn] at h
    obtain ⟨i, hi, heq⟩ := freeIn_rename a (lift σ) (k + 1) h
    cases i with
    | zero => simp [lift] at heq
    | succ j =>
      simp only [lift] at heq
      exact ⟨j, hi, Nat.succ.inj heq⟩
  | .ex a, σ, k, h => by
    simp only [rename, freeIn] at h
    obtain ⟨i, hi, heq⟩ := freeIn_rename a (lift σ) (k + 1) h
    cases i with
    | zero => simp [lift] at heq
    | succ j =>
      simp only [lift] at heq
      exact ⟨j, hi, Nat.succ.inj heq⟩

private theorem chi_congr : ∀ (φ : Formula) (env1 env2 : List Nat) (σ : Nat → Nat),
    GoodEnv env1 → GoodEnv env2 →
    (∀ i, freeIn i φ = true → env1.getD (σ i) 0 = env2.getD i 0) →
    ProvCB (IffC (chi env1 (rename σ φ)) (chi env2 φ))
  | .bot, _, _, _, _, _, _ => pc_iff_refl 1
  | .mem i j, env1, env2, σ, _, _, h => by
    simp only [rename, chi, h i (by simp [freeIn]), h j (by simp [freeIn])]
    exact pc_iff_refl _
  | .eq i j, env1, env2, σ, _, _, h => by
    simp only [rename, chi, h i (by simp [freeIn]), h j (by simp [freeIn])]
    exact pc_iff_refl _
  | .and a b, env1, env2, σ, hg1, hg2, h =>
    iff_congr_and
      (chi_congr a env1 env2 σ hg1 hg2 (fun i hi => h i (by simp [freeIn, hi])))
      (chi_congr b env1 env2 σ hg1 hg2 (fun i hi => h i (by simp [freeIn, hi])))
  | .or a b, env1, env2, σ, hg1, hg2, h =>
    iff_congr_or
      (chi_congr a env1 env2 σ hg1 hg2 (fun i hi => h i (by simp [freeIn, hi])))
      (chi_congr b env1 env2 σ hg1 hg2 (fun i hi => h i (by simp [freeIn, hi])))
  | .imp a b, env1, env2, σ, hg1, hg2, h =>
    iff_congr_ic
      (chi_congr a env1 env2 σ hg1 hg2 (fun i hi => h i (by simp [freeIn, hi])))
      (chi_congr b env1 env2 σ hg1 hg2 (fun i hi => h i (by simp [freeIn, hi])))
  | .all a, env1, env2, σ, hg1, hg2, h => by
    simp only [rename, chi]
    let v1 := firstFresh (liveLabels env1 (.all (rename (lift σ) a)))
    let v2 := firstFresh (liveLabels env2 (.all a))
    let u := max (listMax env1) (listMax env2) + 10
    have hu : NotRes u := ⟨by omega, by omega, by omega⟩
    have hv1 : NotRes v1 := firstFresh_notRes _
    have hv2 : NotRes v2 := firstFresh_notRes _
    have hfv1 : ∀ i, freeIn (i + 1) (rename (lift σ) a) = true → env1.getD i 0 ≠ v1 :=
      fun i hi => firstFresh_ne_free (f := .all (rename (lift σ) a)) hi
    have hfv2 : ∀ i, freeIn (i + 1) a = true → env2.getD i 0 ≠ v2 :=
      fun i hi => firstFresh_ne_free (f := .all a) hi
    have hfu1 : ∀ i, freeIn (i + 1) (rename (lift σ) a) = true → env1.getD i 0 ≠ u := fun i _ => by
      have := getD_le_listMax env1 i; omega
    have hfu2 : ∀ i, freeIn (i + 1) a = true → env2.getD i 0 ≠ u := fun i _ => by
      have := getD_le_listMax env2 i; omega
    have ha1 := chi_alpha_all (a := rename (lift σ) a) hg1 hv1 hu hfv1 hfu1
    have ha2 := chi_alpha_all (a := a) hg2 hv2 hu hfv2 hfu2
    have hgu1 : GoodEnv (u :: env1) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hg1 z hz'
    have hgu2 : GoodEnv (u :: env2) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hg2 z hz'
    have hmid := uc_iff u (chi_congr a (u :: env1) (u :: env2) (lift σ) hgu1 hgu2 (fun i hi => by
      cases i with
      | zero => rfl
      | succ k => exact h k hi))
    exact pc_iff_trans ha1 (pc_iff_trans hmid (pc_iff_symm ha2))
  | .ex a, env1, env2, σ, hg1, hg2, h => by
    simp only [rename, chi]
    let v1 := firstFresh (liveLabels env1 (.ex (rename (lift σ) a)))
    let v2 := firstFresh (liveLabels env2 (.ex a))
    let u := max (listMax env1) (listMax env2) + 10
    have hu : NotRes u := ⟨by omega, by omega, by omega⟩
    have hv1 : NotRes v1 := firstFresh_notRes _
    have hv2 : NotRes v2 := firstFresh_notRes _
    have hfv1 : ∀ i, freeIn (i + 1) (rename (lift σ) a) = true → env1.getD i 0 ≠ v1 :=
      fun i hi => firstFresh_ne_free (f := .ex (rename (lift σ) a)) hi
    have hfv2 : ∀ i, freeIn (i + 1) a = true → env2.getD i 0 ≠ v2 :=
      fun i hi => firstFresh_ne_free (f := .ex a) hi
    have hfu1 : ∀ i, freeIn (i + 1) (rename (lift σ) a) = true → env1.getD i 0 ≠ u := fun i _ => by
      have := getD_le_listMax env1 i; omega
    have hfu2 : ∀ i, freeIn (i + 1) a = true → env2.getD i 0 ≠ u := fun i _ => by
      have := getD_le_listMax env2 i; omega
    have ha1 := chi_alpha_ex (a := rename (lift σ) a) hg1 hv1 hu hfv1 hfu1
    have ha2 := chi_alpha_ex (a := a) hg2 hv2 hu hfv2 hfu2
    have hgu1 : GoodEnv (u :: env1) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hg1 z hz'
    have hgu2 : GoodEnv (u :: env2) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hg2 z hz'
    have hmid := ex_iff u (chi_congr a (u :: env1) (u :: env2) (lift σ) hgu1 hgu2 (fun i hi => by
      cases i with
      | zero => rfl
      | succ k => exact h k hi))
    exact pc_iff_trans ha1 (pc_iff_trans hmid (pc_iff_symm ha2))

private theorem chi_ui {a : Formula} {env : List Nat} {v u : Nat}
    (hge : GoodEnv env) (hv : NotRes v) (hu : NotRes u)
    (hfv : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v) :
    ProvCB (Ic (Uc v (chi (v :: env) a)) (chi (u :: env) a)) := by
  let w := max (max v u) (listMax env) + 10
  have hw : NotRes w := ⟨by omega, by omega, by omega⟩
  have hfw : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ w := fun i _ => by
    have := getD_le_listMax env i; omega
  have halpha := chi_alpha_all (a := a) hge hv hw hfv hfw
  have hgw : GoodEnv (w :: env) := fun z hz => by cases hz with | head => exact hw | tail _ hz' => exact hge z hz'
  have hgu : GoodEnv (u :: env) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hge z hz'
  have hvac_w : Vac w (chi (u :: env) a) :=
    chi_vac hgu hw (fun i hi => by
      cases i with
      | zero => dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
      | succ k => exact hfw k hi)
  have hsub := chi_ec_subst (φ := a) hgu hgw hu hw (fun i _ => by
    cases i with | zero => exact Or.inr ⟨rfl, rfl⟩ | succ k => exact Or.inl rfl)
  exact pc_B_mp (pc_andE1 halpha) (ui_of_ec_subst (by omega) hvac_w hsub)

private theorem chi_exI {a : Formula} {env : List Nat} {v u : Nat}
    (hge : GoodEnv env) (hv : NotRes v) (hu : NotRes u)
    (hfv : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v) :
    ProvCB (Ic (chi (u :: env) a) (ExC v (chi (v :: env) a))) := by
  let w := max (max v u) (listMax env) + 10
  have hw : NotRes w := ⟨by omega, by omega, by omega⟩
  have hfw : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ w := fun i _ => by
    have := getD_le_listMax env i; omega
  have halpha := chi_alpha_ex (a := a) hge hv hw hfv hfw
  have hgw : GoodEnv (w :: env) := fun z hz => by cases hz with | head => exact hw | tail _ hz' => exact hge z hz'
  have hgu : GoodEnv (u :: env) := fun z hz => by cases hz with | head => exact hu | tail _ hz' => exact hge z hz'
  have hvac_w : Vac w (chi (u :: env) a) :=
    chi_vac hgu hw (fun i hi => by
      cases i with
      | zero => dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
      | succ k => exact hfw k hi)
  have hsub := chi_ec_subst (φ := a) hgu hgw hu hw (fun i _ => by
    cases i with | zero => exact Or.inr ⟨rfl, rfl⟩ | succ k => exact Or.inl rfl)
  exact pc_B_mp (ex_intro_of_ec_subst (by omega) hvac_w hsub) (pc_andE2 halpha)

private theorem chi_shift_iff {g : Formula} {env : List Nat} {v : Nat}
    (hge : GoodEnv env) (hv : NotRes v) :
    ProvCB (IffC (chi (v :: env) (shift g)) (chi env g)) := by
  have hgv : GoodEnv (v :: env) := fun z hz => by cases hz with | head => exact hv | tail _ hz' => exact hge z hz'
  exact chi_congr g (v :: env) env Nat.succ hgv hge (fun _ _ => rfl)

private theorem chi_subst_iff {a : Formula} {env : List Nat} (t : Nat)
    (hge : GoodEnv env) :
    ProvCB (IffC (chi env (subst t a)) (chi (env.getD t 0 :: env) a)) := by
  have hgu : GoodEnv (env.getD t 0 :: env) := fun z hz => by
    cases hz with | head => exact goodEnv_getD hge t | tail _ hz' => exact hge z hz'
  exact chi_congr a env (env.getD t 0 :: env) (substMap t) hge hgu (fun i _ => by
    cases i with
    | zero => rfl
    | succ k => rfl)

private theorem ctx_map_iff {α : Type} {f1 f2 : α → Nat} {Γ : List α} {a : Nat}
    (h : ∀ g, g ∈ Γ → ProvCB (IffC (f1 g) (f2 g))) (hp : ProvCtx (Γ.map f1) a) :
    ProvCtx (Γ.map f2) a := by
  induction Γ generalizing a with
  | nil => exact hp
  | cons g gs ih =>
    have hp' : ProvCtx (gs.map f1) (Ic (f1 g) a) := ctx_impI hp
    have hq : ProvCtx (gs.map f2) (Ic (f1 g) a) :=
      ih (fun x hx => h x (List.mem_cons_of_mem g hx)) hp'
    exact ctx_impE_head (ctx_impI (ctx_impE (ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hq)
      (ctx_iffMPR (ctx_lift (h g List.mem_cons_self)) (ctx_mem List.mem_cons_self))))

private theorem nd_to_provCB : ∀ {r : Row}, ND r →
    match r with
    | .seq Γ a => ∀ env : List Nat, GoodEnv env → ProvCtx (Γ.map (chi env)) (chi env a)
    | .branches Γ a b c => ∀ env : List Nat, GoodEnv env →
        ProvCtx (chi env a :: Γ.map (chi env)) (chi env c) ∧
        ProvCtx (chi env b :: Γ.map (chi env)) (chi env c)
  | _, .ctx h => fun env _ => ctx_mem (List.mem_map_of_mem h)
  | _, .pc _ a b => fun env _ => ctx_pc (chi env a) (chi env b)
  | _, .ii h => fun env hge => ctx_impI (nd_to_provCB h env hge)
  | _, .ie h1 h2 => fun env hge => ctx_impE (nd_to_provCB h1 env hge) (nd_to_provCB h2 env hge)
  | _, .exp h => fun env hge => ctx_efq (nd_to_provCB h env hge)
  | _, .ci h1 h2 => fun env hge => ctx_andI (nd_to_provCB h1 env hge) (nd_to_provCB h2 env hge)
  | _, .ce1 h => fun env hge => ctx_andE1 (nd_to_provCB h env hge)
  | _, .ce2 h => fun env hge => ctx_andE2 (nd_to_provCB h env hge)
  | _, .di1 h => fun env hge => ctx_orI1 (nd_to_provCB h env hge)
  | _, .di2 h => fun env hge => ctx_orI2 (nd_to_provCB h env hge)
  | _, .branchPair h1 h2 => fun env hge => ⟨nd_to_provCB h1 env hge, nd_to_provCB h2 env hge⟩
  | _, .de h1 h2 => fun env hge =>
    let ⟨hb1, hb2⟩ := nd_to_provCB h2 env hge
    ctx_orE (nd_to_provCB h1 env hge) hb1 hb2
  | _, .wk hsub h => fun env hge =>
    ctx_wk (fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (hsub g hg)) (nd_to_provCB h env hge)
  | _, .allI (Γ := Γ) (a := a) h => fun env hge => by
    simp only [chi]
    let v := firstFresh (liveLabels env (.all a))
    let w := max v (listMax env) + 10
    have hv : NotRes v := firstFresh_notRes _
    have hw : NotRes w := ⟨by omega, by omega, by omega⟩
    have hfv : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v :=
      fun i hi => firstFresh_ne_free (f := .all a) hi
    have hfw : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ w := fun i _ => by
      have := getD_le_listMax env i; omega
    have hgw : GoodEnv (w :: env) := fun z hz => by cases hz with | head => exact hw | tail _ hz' => exact hge z hz'
    have hbody : ProvCtx ((shiftContext Γ).map (chi (w :: env))) (chi (w :: env) a) :=
      nd_to_provCB h (w :: env) hgw
    have hbody' : ProvCtx (Γ.map (chi env)) (chi (w :: env) a) := by
      unfold shiftContext at hbody
      rw [List.map_map] at hbody
      exact ctx_map_iff (f1 := fun g => chi (w :: env) (shift g)) (f2 := chi env)
        (fun g _ => chi_shift_iff hge hw) hbody
    have hvacΓ : ∀ x, x ∈ Γ.map (chi env) → Vac w x := by
      intro x hx
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
      exact chi_vac hge hw (fun i _ => by have := getD_le_listMax env i; omega)
    have hucw : ProvCtx (Γ.map (chi env)) (Uc w (chi (w :: env) a)) := uc_gen_ctx w hvacΓ hbody'
    exact ctx_iffMPR (ctx_lift (chi_alpha_all hge hv hw hfv hfw)) hucw
  | _, .allE (Γ := Γ) (a := a) t h => fun env hge => by
    have hall : ProvCtx (Γ.map (chi env)) (chi env (.all a)) := nd_to_provCB h env hge
    simp only [chi] at hall
    have hui := chi_ui (a := a) hge (firstFresh_notRes _) (goodEnv_getD hge t)
      (fun i hi => firstFresh_ne_free (f := .all a) hi)
    have hsub := chi_subst_iff (a := a) t hge
    exact ctx_iffMPR (ctx_lift hsub) (ctx_impE (ctx_lift hui) hall)
  | _, .exI (Γ := Γ) (a := a) t h => fun env hge => by
    have hst : ProvCtx (Γ.map (chi env)) (chi env (subst t a)) := nd_to_provCB h env hge
    simp only [chi]
    have hsub := chi_subst_iff (a := a) t hge
    have hex := chi_exI (a := a) hge (firstFresh_notRes _) (goodEnv_getD hge t)
      (fun i hi => firstFresh_ne_free (f := .ex a) hi)
    exact ctx_impE (ctx_lift hex) (ctx_iffMP (ctx_lift hsub) hst)
  | _, .exE (Γ := Γ) (a := a) (c := c) h1 h2 => fun env hge => by
    have hex : ProvCtx (Γ.map (chi env)) (chi env (.ex a)) := nd_to_provCB h1 env hge
    simp only [chi] at hex
    let v := firstFresh (liveLabels env (.ex a))
    let w := max v (listMax env) + 10
    have hv : NotRes v := firstFresh_notRes _
    have hw : NotRes w := ⟨by omega, by omega, by omega⟩
    have hfv : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ v :=
      fun i hi => firstFresh_ne_free (f := .ex a) hi
    have hfw : ∀ i, freeIn (i + 1) a = true → env.getD i 0 ≠ w := fun i _ => by
      have := getD_le_listMax env i; omega
    have hgw : GoodEnv (w :: env) := fun z hz => by cases hz with | head => exact hw | tail _ hz' => exact hge z hz'
    have hexw : ProvCtx (Γ.map (chi env)) (ExC w (chi (w :: env) a)) :=
      ctx_iffMP (ctx_lift (chi_alpha_ex hge hv hw hfv hfw)) hex
    have hb : ProvCtx (chi (w :: env) a :: (shiftContext Γ).map (chi (w :: env))) (chi (w :: env) (shift c)) :=
      nd_to_provCB h2 (w :: env) hgw
    have hb' : ProvCtx (chi (w :: env) a :: Γ.map (chi env)) (chi env c) := by
      have hb1 : ProvCtx ((shiftContext Γ).map (chi (w :: env))) (Ic (chi (w :: env) a) (chi (w :: env) (shift c))) :=
        ctx_impI hb
      unfold shiftContext at hb1
      rw [List.map_map] at hb1
      have hb2 : ProvCtx (Γ.map (chi env)) (Ic (chi (w :: env) a) (chi (w :: env) (shift c))) :=
        ctx_map_iff (f1 := fun g => chi (w :: env) (shift g)) (f2 := chi env)
          (fun g _ => chi_shift_iff hge hw) hb1
      exact ctx_iffMP (ctx_lift (chi_shift_iff hge hw)) (ctx_impE_head hb2)
    have hvacΓ : ∀ x, x ∈ Γ.map (chi env) → Vac w x := by
      intro x hx
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
      exact chi_vac hge hw (fun i _ => by have := getD_le_listMax env i; omega)
    have hvacC : Vac w (chi env c) :=
      chi_vac hge hw (fun i _ => by have := getD_le_listMax env i; omega)
    exact ex_elim_ctx w hvacΓ hvacC hexw hb'

/-! #### The 4 Equality Axioms of `GateTheory` in `ProvCB` -/

private theorem chi0_fixedRefl : ProvCB (chi0 fixedRefl) := by
  unfold chi0 fixedRefl chi
  exact ProvCB.gen _ (chiEq_refl _)

private theorem chi0_fixedSym : ProvCB (chi0 fixedSym) := by
  unfold chi0 fixedSym chi
  exact ProvCB.gen _ (ProvCB.gen _ (chiEq_symm _ _))

private theorem chi0_fixedTrans : ProvCB (chi0 fixedTrans) := by
  unfold chi0 fixedTrans chi
  exact ProvCB.gen _ (ProvCB.gen _ (ProvCB.gen _ (chiEq_trans _ _ _)))

private theorem uc_imp_to_ex_imp (v a b : Nat) :
    ProvCB (Ic (Uc v (Ic a b)) (Ic (ExC v a) (ExC v b))) := by
  have hcontra : ProvCB (Ic (Ic a b) (Ic (Nc b) (Nc a))) :=
    pc_impI (ctx_impI (ctx_notI (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_impE (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (ctx_mem List.mem_cons_self)))))
  apply pc_impI; apply ctx_impI
  unfold ExC
  apply ctx_notI
  have h1 : ProvCtx [Uc v (Nc b), ExC v a, Uc v (Ic a b)] (Uc v (Ic (Nc b) (Nc a))) :=
    ctx_impE (ctx_lift (uc_imp v hcontra))
      (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h2 : ProvCtx [Uc v (Nc b), ExC v a, Uc v (Ic a b)] (Uc v (Nc a)) :=
    ctx_impE (ctx_impE (ctx_lift (ProvCB.ax_h6 (Nc a) v (Nc b))) (ctx_mem List.mem_cons_self)) h1
  exact ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) h2

private theorem chiMem_eq_cong {a b c d : Nat}
    (ha : NotRes a) (hb : NotRes b) (hc : NotRes c) (hd : NotRes d) :
    ProvCB (Ic (chiEq a c) (Ic (chiEq b d) (Ic (chiMem a b) (chiMem c d)))) := by
  apply pc_impI; apply ctx_impI
  have h3 : ProvCtx [chiEq b d, chiEq a c]
      (Uc 3 (Ic (AndC (chiEq a 2) (AndC (chiEq b 3) (Mc 2 3)))
                (AndC (chiEq c 2) (AndC (chiEq d 3) (Mc 2 3))))) :=
    uc_gen_ctx 3 (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact vac_chiEq (by decide) hb.2.2.symm hd.2.2.symm
      · exact vac_chiEq (by decide) ha.2.2.symm hc.2.2.symm) (by
      apply ctx_impI
      let Δ := [AndC (chiEq a 2) (AndC (chiEq b 3) (Mc 2 3)), chiEq b d, chiEq a c]
      have hA2 : ProvCtx Δ (chiEq a 2) := ctx_andE1 (ctx_mem List.mem_cons_self)
      have hB3 : ProvCtx Δ (chiEq b 3) := ctx_andE1 (ctx_andE2 (ctx_mem List.mem_cons_self))
      have hM : ProvCtx Δ (Mc 2 3) := ctx_andE2 (ctx_andE2 (ctx_mem List.mem_cons_self))
      have hca : ProvCtx Δ (chiEq c a) := ctx_impE (ctx_lift (chiEq_symm a c))
        (ctx_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hdb : ProvCtx Δ (chiEq d b) := ctx_impE (ctx_lift (chiEq_symm b d))
        (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      have hC2 : ProvCtx Δ (chiEq c 2) := ctx_impE (ctx_impE (ctx_lift (chiEq_trans c a 2)) hca) hA2
      have hD3 : ProvCtx Δ (chiEq d 3) := ctx_impE (ctx_impE (ctx_lift (chiEq_trans d b 3)) hdb) hB3
      exact ctx_andI hC2 (ctx_andI hD3 hM))
  have hex3 : ProvCtx [chiEq b d, chiEq a c]
      (Ic (ExC 3 (AndC (chiEq a 2) (AndC (chiEq b 3) (Mc 2 3))))
          (ExC 3 (AndC (chiEq c 2) (AndC (chiEq d 3) (Mc 2 3))))) :=
    ctx_impE (ctx_lift (uc_imp_to_ex_imp 3 _ _)) h3
  have h2 : ProvCtx [chiEq b d, chiEq a c]
      (Uc 2 (Ic (ExC 3 (AndC (chiEq a 2) (AndC (chiEq b 3) (Mc 2 3))))
                (ExC 3 (AndC (chiEq c 2) (AndC (chiEq d 3) (Mc 2 3)))))) :=
    uc_gen_ctx 2 (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact vac_chiEq (by decide) hb.2.1.symm hd.2.1.symm
      · exact vac_chiEq (by decide) ha.2.1.symm hc.2.1.symm) hex3
  unfold chiMem
  exact ctx_impE (ctx_lift (uc_imp_to_ex_imp 2 _ _)) h2

private theorem chi0_fixedEqElem : ProvCB (chi0 fixedEqElem) := by
  dsimp only [chi0, fixedEqElem, chi, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact ProvCB.gen _ (ProvCB.gen _ (ProvCB.gen _ (ProvCB.gen _
    (chiMem_eq_cong (firstFresh_notRes _) (firstFresh_notRes _) (firstFresh_notRes _) (firstFresh_notRes _)))))

/-! ### Section 4: Lemma 7.1 (`ProvCB (chi0 (gateSent n θ))`) and Final Theorem -/

private theorem uc_imp_iff_ex_imp {v p q : Nat} (hvq : Vac v q) :
    ProvCB (IffC (Uc v (Ic p q)) (Ic (ExC v p) q)) := by
  apply pc_iffI
  · apply ctx_impI
    have h1 : ProvCB (Ic (Uc v (Ic p q)) (Ic (ExC v p) (ExC v q))) := uc_imp_to_ex_imp v p q
    have h2 : ProvCB (Ic (ExC v q) q) := ex_elim_imp v hvq (pc_I q)
    exact ctx_impE (ctx_lift h2)
      (ctx_impE (ctx_impE (ctx_lift h1) (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)))
        (ctx_mem List.mem_cons_self))
  · have hcase : ProvCtx [Ic (ExC v p) q] (OrC (Uc v (Nc p)) q) := by
      unfold OrC ExC
      apply ctx_impI
      exact ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self)
    refine ctx_orE hcase ?_ ?_
    · have hk : ProvCB (Ic (Nc p) (Ic p q)) :=
        pc_impI (ctx_impI (ctx_efq (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
          (ctx_mem List.mem_cons_self))))
      exact ctx_impE (ctx_lift (uc_imp v hk)) (ctx_mem List.mem_cons_self)
    · have hq : ProvCtx [q, Ic (ExC v p) q] (Uc v q) :=
        ctx_impE (ctx_lift hvq) (ctx_mem List.mem_cons_self)
      exact ctx_impE (ctx_lift (uc_imp v (pc_K q p))) hq

private theorem nc_uc_ic_nc_iff_ex_and (v p q : Nat) :
    ProvCB (IffC (Nc (Uc v (Ic p (Nc q)))) (ExC v (AndC p q))) := by
  have hinner : ProvCB (IffC (Ic p (Nc q)) (Nc (AndC p q))) := by
    unfold AndC
    exact pc_iffI
      (ctx_notI (ctx_notE (ctx_mem List.mem_cons_self) (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))))
      (ctx_dne (ctx_mem List.mem_cons_self))
  exact iff_congr_nc (uc_iff v hinner)

private theorem hullBody_to_and {v p q : Nat} (hvq : Vac v q) :
    ProvCB (Ic (Nc (Uc v (Ic p (Nc q)))) (AndC (ExC v p) q)) := by
  apply pc_impI
  refine ctx_andI ?_ ?_
  · unfold ExC
    apply ctx_notI
    have hk : ProvCB (Ic (Nc p) (Ic p (Nc q))) :=
      pc_impI (ctx_impI (ctx_efq (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_mem List.mem_cons_self))))
    exact ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_impE (ctx_lift (uc_imp v hk)) (ctx_mem List.mem_cons_self))
  · apply ctx_byContra
    have h1 : ProvCtx [Nc q, Nc (Uc v (Ic p (Nc q)))] (Uc v (Nc q)) :=
      ctx_impE (ctx_lift (vac_neg hvq)) (ctx_mem List.mem_cons_self)
    exact ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (ctx_impE (ctx_lift (uc_imp v (pc_K (Nc q) p))) h1)

private def gateBody (θ : Formula) : Formula :=
  .ex
    (.and
      (.imp (rename gateRen0 θ) (.mem 1 0))
      (.all (.imp (.mem 0 1)
        (.and
          (.ex (rename gateRen1 θ))
          (.all (.imp (.all (.imp (.mem 0 1) (.mem 0 2)))
            (.imp (.ex (rename gateRen2 θ))
              (.ex (.and (rename gateRen2 θ) (.mem 0 3))))))))))

private theorem gateBody_provCB_fresh (θ : Formula) (envP : List Nat) (hgeP : GoodEnv envP) :
    let a := listMax envP + 10
    let b := listMax envP + 11
    ProvCB (chi (a :: b :: envP) (gateBody θ)) := by
  intro a b
  have ha : NotRes a := ⟨by omega, by omega, by omega⟩
  have hb : NotRes b := ⟨by omega, by omega, by omega⟩
  have hab : a ≠ b := by omega
  have ha_env : ∀ i, envP.getD i 0 ≠ a := fun i => by have := getD_le_listMax envP i; omega
  have hb_env : ∀ i, envP.getD i 0 ≠ b := fun i => by have := getD_le_listMax envP i; omega
  have hgeAB : GoodEnv (a :: b :: envP) := fun x hx => by
    cases hx with | head => exact ha | tail _ hx => cases hx with | head => exact hb | tail _ hx => exact hgeP x hx
  let rawC := chi (a :: b :: envP) θ
  let pad := Ic (b + rawC + 10) (b + rawC + 10)
  let c := Ic pad rawC
  have hpad : ProvCB pad := pc_I (b + rawC + 10)
  have hc_iff : ProvCB (IffC c rawC) :=
    pc_iffI (ctx_impE (ctx_mem List.mem_cons_self) (ctx_lift hpad))
      (ctx_impI (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hpad_ge : b + rawC + 10 ≤ pad := le_Ic_left _ _
  have hc_gt : pad < c ∧ rawC < c := lt_Ic_of_pos pad rawC (by omega)
  have hc : NotRes c := ⟨by omega, by omega, by omega⟩
  have hca : c ≠ a := by omega
  have hcb : c ≠ b := by omega
  have hc_env : ∀ i, envP.getD i 0 ≠ c := fun i => by have := getD_le_listMax envP i; omega
  have hgeCAB : GoodEnv (c :: a :: b :: envP) := fun x hx => by
    cases hx with | head => exact hc | tail _ hx => exact hgeAB x hx
  have hgeACAB : GoodEnv (a :: c :: a :: b :: envP) := fun x hx => by
    cases hx with | head => exact ha | tail _ hx => exact hgeCAB x hx
  have hgeBACAB : GoodEnv (b :: a :: c :: a :: b :: envP) := fun x hx => by
    cases hx with | head => exact hb | tail _ hx => exact hgeACAB x hx
  have hgeABACAB : GoodEnv (a :: b :: a :: c :: a :: b :: envP) := fun x hx => by
    cases hx with | head => exact ha | tail _ hx => exact hgeBACAB x hx
  -- Subformula definitions of gateBody
  let fQ : Formula := .ex (.and (rename gateRen2 θ) (.mem 0 3))
  let fR : Formula := .ex (rename gateRen2 θ)
  let fSub : Formula := .all (.imp (.mem 0 1) (.mem 0 2))
  let fW : Formula := .all (.imp fSub (.imp fR fQ))
  let fP : Formula := .ex (rename gateRen1 θ)
  let fZ : Formula := .all (.imp (.mem 0 1) (.and fP fW))
  let fBase : Formula := .imp (rename gateRen0 θ) (.mem 1 0)
  -- Helper 1: stepEx ↔ chi (b :: a :: c :: a :: b :: envP) fQ
  let stepEx := Nc (Uc a (Ic c (Nc (Mc a c))))
  have hStepEx : ProvCB (IffC stepEx (chi (b :: a :: c :: a :: b :: envP) fQ)) := by
    have h1 : ProvCB (IffC stepEx (ExC a (AndC c (Mc a c)))) := nc_uc_ic_nc_iff_ex_and a c (Mc a c)
    have h2 : ProvCB (IffC (AndC c (Mc a c))
        (chi (a :: b :: a :: c :: a :: b :: envP) (.and (rename gateRen2 θ) (.mem 0 3)))) := by
      simp only [chi, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have hth : ProvCB (IffC (chi (a :: b :: a :: c :: a :: b :: envP) (rename gateRen2 θ)) rawC) :=
        chi_congr θ (a :: b :: a :: c :: a :: b :: envP) (a :: b :: envP) gateRen2 hgeABACAB hgeAB
          (fun i _ => by
            cases i with
            | zero => rfl
            | succ i1 =>
              cases i1 with
              | zero => rfl
              | succ k => rfl)
      exact iff_congr_and (pc_iff_trans hc_iff (pc_iff_symm hth)) (mc_iff_chiMem ha hc)
    have h3 : ProvCB (IffC (ExC a (chi (a :: b :: a :: c :: a :: b :: envP) (.and (rename gateRen2 θ) (.mem 0 3))))
        (chi (b :: a :: c :: a :: b :: envP) fQ)) := by
      simp only [fQ, chi]
      refine chi_alpha_ex (a := .and (rename gateRen2 θ) (.mem 0 3)) hgeBACAB ha (firstFresh_notRes _) ?_
        (fun i hi => firstFresh_ne_free (f := .ex (.and (rename gateRen2 θ) (.mem 0 3))) hi)
      intro i hi
      simp only [freeIn, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with hren | hmem
      · obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen2 (i + 1) hren
        cases j with
        | zero => simp [gateRen2] at hj
        | succ j1 =>
          cases j1 with
          | zero =>
            simp [gateRen2] at hj
            have hi0 : i = 0 := by omega
            rw [hi0]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hab.symm
          | succ k =>
            simp [gateRen2] at hj
            have hik : i = k + 5 := by omega
            rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact ha_env k
      · rcases hmem with h0 | h3
        · omega
        · have hi2 : i = 2 := by omega
          rw [hi2]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hca
    exact pc_iff_trans h1 (pc_iff_trans (ex_iff a h2) h3)
  -- Helper 2: stepAll ↔ chi (b :: a :: c :: a :: b :: envP) (.imp fR fQ)
  let stepAll := Uc a (Ic c stepEx)
  have hVacStepEx : Vac a stepEx := by
    refine vac_of_iff (pc_iff_symm hStepEx) (chi_vac hgeBACAB ha ?_)
    intro i hi
    simp only [fQ, freeIn, Bool.or_eq_true, beq_iff_eq] at hi
    rcases hi with hren | hmem
    · obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen2 (i + 1) hren
      cases j with
      | zero => simp [gateRen2] at hj
      | succ j1 =>
        cases j1 with
        | zero =>
          simp [gateRen2] at hj
          have hi0 : i = 0 := by omega
          rw [hi0]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hab.symm
        | succ k =>
          simp [gateRen2] at hj
          have hik : i = k + 5 := by omega
          rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact ha_env k
    · rcases hmem with h0 | h3
      · omega
      · have hi2 : i = 2 := by omega
        rw [hi2]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hca
  have hStepAll : ProvCB (IffC stepAll (chi (b :: a :: c :: a :: b :: envP) (.imp fR fQ))) := by
    have h1 : ProvCB (IffC stepAll (Ic (ExC a c) stepEx)) := uc_imp_iff_ex_imp hVacStepEx
    have hR : ProvCB (IffC (ExC a c) (chi (b :: a :: c :: a :: b :: envP) fR)) := by
      have hth : ProvCB (IffC (chi (a :: b :: a :: c :: a :: b :: envP) (rename gateRen2 θ)) rawC) :=
        chi_congr θ (a :: b :: a :: c :: a :: b :: envP) (a :: b :: envP) gateRen2 hgeABACAB hgeAB
          (fun i _ => by cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ k => rfl)
      have haR : ProvCB (IffC (ExC a (chi (a :: b :: a :: c :: a :: b :: envP) (rename gateRen2 θ)))
          (chi (b :: a :: c :: a :: b :: envP) fR)) := by
        simp only [fR, chi]
        refine chi_alpha_ex (a := rename gateRen2 θ) hgeBACAB ha (firstFresh_notRes _) ?_
          (fun i hi => firstFresh_ne_free (f := .ex (rename gateRen2 θ)) hi)
        intro i hi
        obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen2 (i + 1) hi
        cases j with
        | zero => simp [gateRen2] at hj
        | succ j1 =>
          cases j1 with
          | zero =>
            simp [gateRen2] at hj
            have hi0 : i = 0 := by omega
            rw [hi0]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hab.symm
          | succ k =>
            simp [gateRen2] at hj
            have hik : i = k + 5 := by omega
            rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact ha_env k
      exact pc_iff_trans (ex_iff a (pc_iff_trans hc_iff (pc_iff_symm hth))) haR
    exact pc_iff_trans h1 (iff_congr_ic hR hStepEx)
  -- Helper 3: subBA ↔ chi (b :: a :: c :: a :: b :: envP) fSub
  let subBA := Uc c (Ic (Mc c b) (Mc c a))
  have hSubBA : ProvCB (IffC subBA (chi (b :: a :: c :: a :: b :: envP) fSub)) := by
    have hinner : ProvCB (IffC (Ic (Mc c b) (Mc c a))
        (chi (c :: b :: a :: c :: a :: b :: envP) (.imp (.mem 0 1) (.mem 0 2)))) := by
      simp only [chi, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact iff_congr_ic (mc_iff_chiMem hc hb) (mc_iff_chiMem hc ha)
    have halpha : ProvCB (IffC (Uc c (chi (c :: b :: a :: c :: a :: b :: envP) (.imp (.mem 0 1) (.mem 0 2))))
        (chi (b :: a :: c :: a :: b :: envP) fSub)) := by
      simp only [fSub, chi]
      refine chi_alpha_all (a := .imp (.mem 0 1) (.mem 0 2)) hgeBACAB hc (firstFresh_notRes _) ?_
        (fun i hi => firstFresh_ne_free (f := .all (.imp (.mem 0 1) (.mem 0 2))) hi)
      intro i hi
      simp only [freeIn, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with (h0 | h1) | (h0 | h2)
      · omega
      · have hi0 : i = 0 := by omega
        rw [hi0]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hcb.symm
      · omega
      · have hi1 : i = 1 := by omega
        rw [hi1]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hca.symm
    exact pc_iff_trans (uc_iff c hinner) halpha
  -- Helper 4: hullW = Uc b (Ic subBA stepAll) ↔ chi (a :: c :: a :: b :: envP) fW
  let hullW := Uc b (Ic subBA stepAll)
  have hHullW : ProvCB (IffC hullW (chi (a :: c :: a :: b :: envP) fW)) := by
    have hinner : ProvCB (IffC (Ic subBA stepAll)
        (chi (b :: a :: c :: a :: b :: envP) (.imp fSub (.imp fR fQ)))) :=
      iff_congr_ic hSubBA hStepAll
    have halpha : ProvCB (IffC (Uc b (chi (b :: a :: c :: a :: b :: envP) (.imp fSub (.imp fR fQ))))
        (chi (a :: c :: a :: b :: envP) fW)) := by
      simp only [fW, chi]
      refine chi_alpha_all (a := .imp fSub (.imp fR fQ)) hgeACAB hb (firstFresh_notRes _) ?_
        (fun i hi => firstFresh_ne_free (f := .all (.imp fSub (.imp fR fQ))) hi)
      intro i hi
      simp only [fSub, fR, fQ, freeIn, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with ((h0 | h1) | (h0 | h2)) | hren1 | (hren2 | (h0 | h3))
      · omega
      · omega
      · omega
      · have hi0 : i = 0 := by omega
        rw [hi0]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hab
      · obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen2 (i + 2) hren1
        cases j with
        | zero => simp [gateRen2] at hj
        | succ j1 =>
          cases j1 with
          | zero => simp [gateRen2] at hj
          | succ k =>
            simp [gateRen2] at hj
            have hik : i = k + 4 := by omega
            rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact hb_env k
      · obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen2 (i + 2) hren2
        cases j with
        | zero => simp [gateRen2] at hj
        | succ j1 =>
          cases j1 with
          | zero => simp [gateRen2] at hj
          | succ k =>
            simp [gateRen2] at hj
            have hik : i = k + 4 := by omega
            rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact hb_env k
      · omega
      · have hi1 : i = 1 := by omega
        rw [hi1]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hcb
    exact pc_iff_trans (uc_iff b hinner) halpha
  -- Helper 5: Vac b hullW, and hullBody → chi (a :: c :: a :: b :: envP) (.and fP fW)
  have hVacHullW : Vac b hullW := by
    refine vac_of_iff (pc_iff_symm hHullW) (chi_vac hgeACAB hb ?_)
    intro i hi
    simp only [fW, fSub, fR, fQ, freeIn, Bool.or_eq_true, beq_iff_eq] at hi
    rcases hi with ((h0 | h1) | (h0 | h2)) | hren1 | (hren2 | (h0 | h3))
    · omega
    · omega
    · omega
    · have hi0 : i = 0 := by omega
      rw [hi0]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hab
    · obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen2 (i + 2) hren1
      cases j with
      | zero => simp [gateRen2] at hj
      | succ j1 =>
        cases j1 with
        | zero => simp [gateRen2] at hj
        | succ k =>
          simp [gateRen2] at hj
          have hik : i = k + 4 := by omega
          rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact hb_env k
    · obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen2 (i + 2) hren2
      cases j with
      | zero => simp [gateRen2] at hj
      | succ j1 =>
        cases j1 with
        | zero => simp [gateRen2] at hj
        | succ k =>
          simp [gateRen2] at hj
          have hik : i = k + 4 := by omega
          rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact hb_env k
    · omega
    · have hi1 : i = 1 := by omega
      rw [hi1]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hcb
  let hullBody := Nc (Uc b (Ic c (Nc hullW)))
  have hHullBody : ProvCB (Ic hullBody (chi (a :: c :: a :: b :: envP) (.and fP fW))) := by
    have hsplit : ProvCB (Ic hullBody (AndC (ExC b c) hullW)) := hullBody_to_and hVacHullW
    have hP : ProvCB (IffC (ExC b c) (chi (a :: c :: a :: b :: envP) fP)) := by
      have hth : ProvCB (IffC (chi (b :: a :: c :: a :: b :: envP) (rename gateRen1 θ)) rawC) :=
        chi_congr θ (b :: a :: c :: a :: b :: envP) (a :: b :: envP) gateRen1 hgeBACAB hgeAB
          (fun i _ => by cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ k => rfl)
      have haP : ProvCB (IffC (ExC b (chi (b :: a :: c :: a :: b :: envP) (rename gateRen1 θ)))
          (chi (a :: c :: a :: b :: envP) fP)) := by
        simp only [fP, chi]
        refine chi_alpha_ex (a := rename gateRen1 θ) hgeACAB hb (firstFresh_notRes _) ?_
          (fun i hi => firstFresh_ne_free (f := .ex (rename gateRen1 θ)) hi)
        intro i hi
        obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen1 (i + 1) hi
        cases j with
        | zero =>
          simp [gateRen1] at hj
          have hi0 : i = 0 := by omega
          rw [hi0]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hab
        | succ j1 =>
          cases j1 with
          | zero => simp [gateRen1] at hj
          | succ k =>
            simp [gateRen1] at hj
            have hik : i = k + 4 := by omega
            rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact hb_env k
      exact pc_iff_trans (ex_iff b (pc_iff_trans hc_iff (pc_iff_symm hth))) haP
    exact pc_B_mp hsplit (pc_andE1 (iff_congr_and hP hHullW))
  -- Helper 6: Nc (gateG a b c) → chi (c :: a :: b :: envP) (.and fBase fZ)
  have hMain : ProvCB (Ic (Nc (gateG a b c)) (chi (c :: a :: b :: envP) (.and fBase fZ))) := by
    have hbase : ProvCB (IffC (Ic c (Mc a c)) (chi (c :: a :: b :: envP) fBase)) := by
      simp only [fBase, chi, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      have hth : ProvCB (IffC (chi (c :: a :: b :: envP) (rename gateRen0 θ)) rawC) :=
        chi_congr θ (c :: a :: b :: envP) (a :: b :: envP) gateRen0 hgeCAB hgeAB
          (fun i _ => by cases i with | zero => rfl | succ i1 => cases i1 with | zero => rfl | succ k => rfl)
      exact iff_congr_ic (pc_iff_trans hc_iff (pc_iff_symm hth)) (mc_iff_chiMem ha hc)
    have hlhs_imp : ProvCB (Ic (Uc a (Ic (Mc a c) hullBody)) (chi (c :: a :: b :: envP) fZ)) := by
      have h1 : ProvCB (Ic (Ic (Mc a c) hullBody)
          (chi (a :: c :: a :: b :: envP) (.imp (.mem 0 1) (.and fP fW)))) := by
        simp only [chi, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        apply pc_impI; apply ctx_impI
        exact ctx_impE (ctx_lift hHullBody)
          (ctx_impE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
            (ctx_iffMPR (ctx_lift (mc_iff_chiMem ha hc)) (ctx_mem List.mem_cons_self)))
      have haZ : ProvCB (IffC (Uc a (chi (a :: c :: a :: b :: envP) (.imp (.mem 0 1) (.and fP fW))))
          (chi (c :: a :: b :: envP) fZ)) := by
        simp only [fZ, chi]
        refine chi_alpha_all (a := .imp (.mem 0 1) (.and fP fW)) hgeCAB ha (firstFresh_notRes _) ?_
          (fun i hi => firstFresh_ne_free (f := .all (.imp (.mem 0 1) (.and fP fW))) hi)
        intro i hi
        simp only [fP, fW, fSub, fR, fQ, freeIn, Bool.or_eq_true, beq_iff_eq] at hi
        rcases hi with (h0 | h1) | hren0 | (((h0 | h1) | (h0 | h2)) | hren1 | (hren2 | (h0 | h3)))
        · omega
        · have hi0 : i = 0 := by omega
          rw [hi0]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hca
        · obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen1 (i + 2) hren0
          cases j with
          | zero => simp [gateRen1] at hj
          | succ j1 =>
            cases j1 with
            | zero => simp [gateRen1] at hj
            | succ k =>
              simp [gateRen1] at hj
              have hik : i = k + 3 := by omega
              rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact ha_env k
        · omega
        · omega
        · omega
        · omega
        · obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen2 (i + 3) hren1
          cases j with
          | zero => simp [gateRen2] at hj
          | succ j1 =>
            cases j1 with
            | zero => simp [gateRen2] at hj
            | succ k =>
              simp [gateRen2] at hj
              have hik : i = k + 3 := by omega
              rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact ha_env k
        · obtain ⟨j, _, hj⟩ := freeIn_rename θ gateRen2 (i + 3) hren2
          cases j with
          | zero => simp [gateRen2] at hj
          | succ j1 =>
            cases j1 with
            | zero => simp [gateRen2] at hj
            | succ k =>
              simp [gateRen2] at hj
              have hik : i = k + 3 := by omega
              rw [hik]; dsimp only [List.getD, List.getElem?_cons_succ]; exact ha_env k
        · omega
        · have hi0 : i = 0 := by omega
          rw [hi0]; dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; exact hca
      exact pc_B_mp (uc_imp a h1) (pc_andE1 haZ)
    apply pc_impI
    have h1 : ProvCtx [Nc (gateG a b c)] (Uc a (Ic (Mc a c) hullBody)) := by
      apply ctx_byContra
      refine ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
      unfold gateG; apply ctx_impI
      exact ctx_efq (ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_mem List.mem_cons_self))
    have h2 : ProvCtx [Nc (gateG a b c)] (Ic c (Mc a c)) := by
      apply ctx_byContra
      refine ctx_notE (ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
      unfold gateG; apply ctx_impI
      exact ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ctx_andI (ctx_iffMP (ctx_lift hbase) h2) (ctx_impE (ctx_lift hlhs_imp) h1)
  -- Wrap in ExC c and alpha-rename c to firstFresh!
  have hExC : ProvCB (ExC c (chi (c :: a :: b :: envP) (.and fBase fZ))) :=
    ProvCB.mp (ex_imp c hMain) (gate_hull a b c hca hcb)
  have haC : ProvCB (IffC (ExC c (chi (c :: a :: b :: envP) (.and fBase fZ)))
      (chi (a :: b :: envP) (gateBody θ))) := by
    simp only [gateBody, chi]
    refine chi_alpha_ex (a := .and fBase fZ) hgeAB hc (firstFresh_notRes _) ?_
      (fun i hi => firstFresh_ne_free (f := gateBody θ) hi)
    intro i _
    cases i with
    | zero => exact hca.symm
    | succ i1 =>
      cases i1 with
      | zero => exact hcb.symm
      | succ k => exact hc_env k
  exact ProvCB.mp (pc_andE1 haC) hExC

private theorem gateSent_env_provCB (θ : Formula) :
    ∀ (n : Nat) (env : List Nat), GoodEnv env →
      ProvCB (chi env (allPrefix n (.all (.all (gateBody θ)))))
  | 0, env, hge => by
    simp only [allPrefix, chi]
    let lu := firstFresh (liveLabels env (.all (.all (gateBody θ))))
    let lv := firstFresh (liveLabels (lu :: env) (.all (gateBody θ)))
    have hlu : NotRes lu := firstFresh_notRes _
    have hlv : NotRes lv := firstFresh_notRes _
    let a := listMax env + 10
    let b := listMax env + 11
    have ha : NotRes a := ⟨by omega, by omega, by omega⟩
    have hb : NotRes b := ⟨by omega, by omega, by omega⟩
    have hfresh : ProvCB (chi (a :: b :: env) (gateBody θ)) := gateBody_provCB_fresh θ env hge
    have hgb : GoodEnv (b :: env) := fun x hx => by cases hx with | head => exact hb | tail _ hx => exact hge x hx
    have hgu : GoodEnv (lu :: env) := fun x hx => by cases hx with | head => exact hlu | tail _ hx => exact hge x hx
    have hallA : ProvCB (chi (b :: env) (.all (gateBody θ))) := by
      simp only [chi]
      have hα := chi_alpha_all (a := gateBody θ) hgb ha (firstFresh_notRes _)
        (fun i _ => by
          cases i with
          | zero => dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; omega
          | succ k =>
            have hget : (b :: env).getD (k + 1) 0 = env.getD k 0 := rfl
            rw [hget]; have := getD_le_listMax env k; omega)
        (fun i hi => firstFresh_ne_free (f := .all (gateBody θ)) hi)
      exact ProvCB.mp (pc_andE1 hα) (ProvCB.gen a hfresh)
    have hallB : ProvCB (Uc b (chi (b :: env) (.all (gateBody θ)))) := ProvCB.gen b hallA
    have hinstU : ProvCB (chi (lu :: env) (.all (gateBody θ))) :=
      ProvCB.mp (chi_ui (a := .all (gateBody θ)) hge hb hlu
        (fun i _ => by have := getD_le_listMax env i; omega)) hallB
    simp only [chi] at hinstU
    exact ProvCB.gen lu hinstU
  | n + 1, env, hge => by
    simp only [allPrefix, chi]
    let v := firstFresh (liveLabels env (.all (allPrefix n (.all (.all (gateBody θ))))))
    have hgv : GoodEnv (v :: env) := fun x hx => by
      cases hx with | head => exact firstFresh_notRes _ | tail _ hx => exact hge x hx
    exact ProvCB.gen v (gateSent_env_provCB θ n (v :: env) hgv)

private theorem gateTheory_provCB {q : Formula} (hq : GateTheory q) : ProvCB (chi0 q) := by
  rcases hq with rfl | rfl | rfl | rfl | ⟨n, θ, _, rfl⟩
  · exact chi0_fixedRefl
  · exact chi0_fixedSym
  · exact chi0_fixedTrans
  · exact chi0_fixedEqElem
  · exact gateSent_env_provCB θ n [] (fun _ h => nomatch h)

private theorem provC_fol_and_gate_sent_aux :
    (∀ a : Nat, ProvCB (Ic 1 a)) ∧
    (∀ φ : Formula, Closed φ → GateProvable φ → ProvCB (chi0 φ)) := by
  refine ⟨pc_efq, ?_⟩
  intro φ _ ⟨Γ, hΓ, hND⟩
  have hctx : ProvCtx (Γ.map chi0) (chi0 φ) := nd_to_provCB hND [] (fun _ h => nomatch h)
  have hall : ∀ x, x ∈ Γ.map chi0 → ProvCB x := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact gateTheory_provCB (hΓ q hq)
  clear hND hΓ
  induction Γ with
  | nil => exact hctx
  | cons g gs ih =>
    exact ih (ProvCB.mp hctx (hall (chi0 g) List.mem_cons_self))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem solution :
    (∀ a : Nat, PalomarZF207ChiGate.ProvCB (PalomarZF207Calc.Ic 1 a)) ∧
    (∀ φ : Formula, Closed φ → PalomarZF207ChiGate.GateProvable φ →
      PalomarZF207ChiGate.ProvCB (PalomarZF207ChiGate.chi0 φ)) :=
  provC_fol_and_gate_sent_aux

