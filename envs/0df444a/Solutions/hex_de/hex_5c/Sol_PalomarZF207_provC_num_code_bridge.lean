-- Prove2me | solution 1 for PalomarZF207.provC_num_code_bridge
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-29T22:57:41.281126+00:00
-- url     : https://prove2.me/submissions/b387bcb3-1683-49f5-a878-da37abe457ce

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_ab.hex_6b.Def_palomar_zf207_calc
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_25.hex_ed.Def_palomar_zf207_chi_gate
import Theorems.hex_02.hex_64.Thm_PalomarZF207_zf_beta_coding
import Theorems.hex_07.hex_4d.Thm_PalomarZF207_arith_provC_equiv
import Theorems.hex_3e.hex_da.Thm_PalomarZF207_gate_model_absorption
import Theorems.hex_74.hex_35.Thm_PalomarZF207_provC_box_diag
import Theorems.hex_cb.hex_8e.Thm_PalomarZF207_provC_fol_and_gate_sent
import Theorems.hex_95.hex_2e.Thm_PalomarZF207_internal_calc_arith_sys

open PalomarZF207
open PalomarZF207History
open PalomarZF207Calc
open PalomarZF207Internal
open PalomarZF207ChiGate

namespace SolSigma1Main

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Lightweight `HilbSys` & `NatV` Wrapper from `internal_calc_arith_sys` -/

private structure HilbSys (α : Type) where
  zero : α
  one : α
  ic : α → α → α
  uc : α → α → α
  prov : α → Prop
  mp : ∀ {a b}, prov (ic a b) → prov a → prov b
  gen : ∀ a {b}, prov b → prov (uc a b)
  pc_K : ∀ a b, prov (ic a (ic b a))
  pc_S : ∀ a b c, prov (ic (ic a (ic b c)) (ic (ic a b) (ic a c)))
  pc_Peirce : ∀ a b, prov (ic (ic (ic a b) a) a)
  pc_efq : ∀ a, prov (ic one a)
  ax_h1 : ∀ x y, prov (ic (ic (uc y (ic (uc y x) one)) one) x)
  ax_h2 : ∀ x y z, prov (ic (uc y (uc z x)) (uc z (uc y x)))
  ax_h6 : ∀ x y z, prov (ic (uc y z) (ic (uc y (ic z x)) (uc y x)))
  uc_elim_prov : ∀ v {a}, prov (uc v a) → prov a

namespace HilbSys
section Ops
variable {α : Type} (S : HilbSys α)

def nc (b : α) : α := S.ic b S.one
def andC (a b : α) : α := S.nc (S.ic a (S.nc b))
def orC (a b : α) : α := S.ic (S.nc a) b
def iffC (a b : α) : α := S.andC (S.ic a b) (S.ic b a)
def exC (v b : α) : α := S.nc (S.uc v (S.nc b))
def Vac (v a : α) : Prop := S.prov (S.ic a (S.uc v a))
abbrev ProvCtx (Γ : List α) (a : α) : Prop := S.prov (Γ.foldr S.ic a)

theorem pc_I (a : α) : S.prov (S.ic a a) :=
  S.mp (S.mp (S.pc_S a (S.ic a a) a) (S.pc_K a (S.ic a a))) (S.pc_K a a)

theorem pc_B' (a b c : α) : S.prov (S.ic (S.ic b c) (S.ic (S.ic a b) (S.ic a c))) :=
  S.mp (S.mp (S.pc_S (S.ic b c) (S.ic a (S.ic b c)) (S.ic (S.ic a b) (S.ic a c)))
    (S.mp (S.pc_K _ (S.ic b c)) (S.pc_S a b c))) (S.pc_K (S.ic b c) a)

theorem pc_Swap (a b c : α) : S.prov (S.ic (S.ic a (S.ic b c)) (S.ic b (S.ic a c))) :=
  S.mp (S.mp (S.pc_S (S.ic a (S.ic b c)) (S.ic b (S.ic a b)) (S.ic b (S.ic a c)))
    (S.mp (S.mp (S.pc_B' (S.ic a (S.ic b c)) (S.ic (S.ic a b) (S.ic a c)) _)
      (S.pc_B' b (S.ic a b) (S.ic a c))) (S.pc_S a b c)))
    (S.mp (S.pc_K _ (S.ic a (S.ic b c))) (S.pc_K b a))

theorem pc_B (a b c : α) : S.prov (S.ic (S.ic a b) (S.ic (S.ic b c) (S.ic a c))) :=
  S.mp (S.pc_Swap (S.ic b c) (S.ic a b) (S.ic a c)) (S.pc_B' a b c)

theorem pc_B_mp {a b c : α} (h1 : S.prov (S.ic a b)) (h2 : S.prov (S.ic b c)) : S.prov (S.ic a c) :=
  S.mp (S.mp (S.pc_B a b c) h1) h2

theorem ctx_lift {Γ : List α} {a : α} (h : S.prov a) : S.ProvCtx Γ a := by
  induction Γ with | nil => exact h | cons g gs ih => exact S.mp (S.pc_K _ g) ih

theorem pc_lift_imp2 {g x y z : α} (h : S.prov (S.ic x (S.ic y z))) :
    S.prov (S.ic (S.ic g x) (S.ic (S.ic g y) (S.ic g z))) :=
  S.pc_B_mp (S.mp (S.pc_B' g x (S.ic y z)) h) (S.pc_S g y z)

theorem ctx_mp_gen (Γ : List α) (a b : α) :
    S.prov (S.ic (Γ.foldr S.ic (S.ic a b)) (S.ic (Γ.foldr S.ic a) (Γ.foldr S.ic b))) := by
  induction Γ with | nil => exact S.pc_I _ | cons g gs ih => exact S.pc_lift_imp2 ih

theorem ctx_impE {Γ : List α} {a b : α} (h1 : S.ProvCtx Γ (S.ic a b)) (h2 : S.ProvCtx Γ a) : S.ProvCtx Γ b :=
  S.mp (S.mp (S.ctx_mp_gen Γ a b) h1) h2

theorem ctx_impI_gen (Γ : List α) (a b : α) :
    S.prov (S.ic (S.ic a (Γ.foldr S.ic b)) (Γ.foldr S.ic (S.ic a b))) := by
  induction Γ with
  | nil => exact S.pc_I _
  | cons g gs ih => exact S.pc_B_mp (S.pc_Swap a g (gs.foldr S.ic b)) (S.mp (S.pc_B' g _ _) ih)

theorem ctx_impI {Γ : List α} {a b : α} (h : S.ProvCtx (a :: Γ) b) : S.ProvCtx Γ (S.ic a b) :=
  S.mp (S.ctx_impI_gen Γ a b) h

theorem ctx_impE_gen (Γ : List α) (a b : α) :
    S.prov (S.ic (Γ.foldr S.ic (S.ic a b)) (S.ic a (Γ.foldr S.ic b))) := by
  induction Γ with
  | nil => exact S.pc_I _
  | cons g gs ih => exact S.pc_B_mp (S.mp (S.pc_B' g _ _) ih) (S.pc_Swap g a (gs.foldr S.ic b))

theorem ctx_impE_head {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.ic a b)) : S.ProvCtx (a :: Γ) b :=
  S.mp (S.ctx_impE_gen Γ a b) h

theorem ctx_mem {Γ : List α} {a : α} (h : a ∈ Γ) : S.ProvCtx Γ a := by
  induction Γ with
  | nil => cases h
  | cons g gs ih =>
    cases h with
    | head => exact S.ctx_impE_head (S.ctx_lift (S.pc_I a))
    | tail _ h' => exact S.mp (S.pc_K _ g) (ih h')

theorem ctx_wk {Γ Δ : List α} {a : α} (hsub : ∀ x, x ∈ Γ → x ∈ Δ) (h : S.ProvCtx Γ a) : S.ProvCtx Δ a := by
  induction Γ generalizing a with
  | nil => exact S.ctx_lift h
  | cons g gs ih =>
    exact S.ctx_impE (ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (S.ctx_impI h)) (S.ctx_mem (hsub g List.mem_cons_self))

theorem ctx_efq {Γ : List α} {a : α} (h : S.ProvCtx Γ S.one) : S.ProvCtx Γ a := S.ctx_impE (S.ctx_lift (S.pc_efq a)) h
theorem ctx_byContra {Γ : List α} {a : α} (h : S.ProvCtx (S.nc a :: Γ) S.one) : S.ProvCtx Γ a :=
  S.ctx_impE (S.ctx_lift (S.pc_Peirce a S.one)) (S.ctx_impI (S.ctx_efq h))
theorem ctx_notI {Γ : List α} {a : α} (h : S.ProvCtx (a :: Γ) S.one) : S.ProvCtx Γ (S.nc a) := S.ctx_impI h
theorem ctx_notE {Γ : List α} {a : α} (hn : S.ProvCtx Γ (S.nc a)) (ha : S.ProvCtx Γ a) : S.ProvCtx Γ S.one := S.ctx_impE hn ha
theorem ctx_dne {Γ : List α} {a : α} (h : S.ProvCtx Γ (S.nc (S.nc a))) : S.ProvCtx Γ a :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h) (S.ctx_mem List.mem_cons_self))
theorem ctx_andI {Γ : List α} {a b : α} (ha : S.ProvCtx Γ a) (hb : S.ProvCtx Γ b) : S.ProvCtx Γ (S.andC a b) :=
  S.ctx_notI (S.ctx_notE (S.ctx_impE (S.ctx_mem List.mem_cons_self) (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) ha))
    (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hb))
theorem ctx_andE1 {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.andC a b)) : S.ProvCtx Γ a :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h)
    (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self)))))
theorem ctx_andE2 {Γ : List α} {a b : α} (h : S.ProvCtx Γ (S.andC a b)) : S.ProvCtx Γ b :=
  S.ctx_byContra (S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h)
    (S.ctx_impI (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))))
theorem ctx_orE {Γ : List α} {a b c : α}
    (hor : S.ProvCtx Γ (S.orC a b)) (ha : S.ProvCtx (a :: Γ) c) (hb : S.ProvCtx (b :: Γ) c) : S.ProvCtx Γ c := by
  apply S.ctx_byContra
  have hna : S.ProvCtx (S.nc c :: Γ) (S.nc a) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) ha))
  have hnb : S.ProvCtx (S.nc c :: Γ) (S.nc b) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hb))
  exact S.ctx_notE hnb (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hor) hna)
theorem pc_impI {a b : α} (h : S.ProvCtx [a] b) : S.prov (S.ic a b) := h
theorem uc_imp (v : α) {a b : α} (h : S.prov (S.ic a b)) : S.prov (S.ic (S.uc v a) (S.uc v b)) :=
  S.mp (S.mp (S.pc_Swap _ _ _) (S.ax_h6 b v a)) (S.gen v h)
theorem ex_imp (v : α) {a b : α} (h : S.prov (S.ic a b)) : S.prov (S.ic (S.exC v a) (S.exC v b)) := by
  have h1 : S.prov (S.ic (S.nc b) (S.nc a)) :=
    S.pc_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_lift h) (S.ctx_mem List.mem_cons_self))))
  exact S.pc_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    (S.ctx_impE (S.ctx_lift (S.uc_imp v h1)) (S.ctx_mem List.mem_cons_self))))

theorem uc_gen_ctx (v : α) {Γ : List α} {a : α}
    (hvac : ∀ g, g ∈ Γ → S.Vac v g) (h : S.ProvCtx Γ a) : S.ProvCtx Γ (S.uc v a) := by
  induction Γ generalizing a with
  | nil => exact S.gen v h
  | cons g gs ih =>
    have h1 := ih (fun x hx => hvac x (List.mem_cons_of_mem _ hx)) (S.ctx_impI h)
    have h2 : S.ProvCtx gs (S.ic (S.uc v g) (S.uc v a)) :=
      S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 a v g))) h1
    exact S.ctx_impE_head (S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
      (S.ctx_impE (S.ctx_lift (hvac g List.mem_cons_self)) (S.ctx_mem List.mem_cons_self))))

def VacUnder (E0 v a : α) : Prop := S.ProvCtx [E0] (S.ic a (S.uc v a))

theorem uc_gen_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (h : S.ProvCtx (Γ ++ [E0]) a) :
    S.ProvCtx (Γ ++ [E0]) (S.uc v a) := by
  induction Γ generalizing a with
  | nil => exact S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h
  | cons g gs ih =>
    have h1 := ih (fun x hx => hvac x (List.mem_cons_of_mem _ hx)) (S.ctx_impI h)
    have h2 : S.ProvCtx (gs ++ [E0]) (S.ic (S.uc v g) (S.uc v a)) :=
      S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 a v g))) h1
    have hvg : S.ProvCtx (g :: (gs ++ [E0])) (S.ic g (S.uc v g)) :=
      S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_of_mem _ (List.mem_append_right gs List.mem_cons_self) | tail _ h => cases h) (hvac g List.mem_cons_self)
    exact S.ctx_impE_head (S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
      (S.ctx_impE hvg (S.ctx_mem List.mem_cons_self))))

theorem vacUnder_neg {E0 v a : α} (hE0 : S.Vac v E0) (ha : S.VacUnder E0 v a) : S.VacUnder E0 v (S.nc a) := by
  have h1 : S.ProvCtx [E0] (S.ic (S.nc (S.uc v a)) (S.nc a)) :=
    S.ctx_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) ha) (S.ctx_mem List.mem_cons_self))))
  have h2 : S.ProvCtx [E0] (S.ic (S.uc v (S.nc (S.uc v a))) (S.uc v (S.nc a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.nc a) v (S.nc (S.uc v a)))))
      (S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h1)
  have h3 : S.prov (S.ic (S.nc a) (S.uc v (S.nc (S.uc v a)))) :=
    S.pc_impI (S.ctx_byContra (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_impE (S.ctx_lift (S.ax_h1 a v)) (S.ctx_mem List.mem_cons_self))))
  exact S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2)
    (S.ctx_impE (S.ctx_lift h3) (S.ctx_mem List.mem_cons_self)))

theorem vacUnder_ic {E0 v a b : α} (hE0 : S.Vac v E0) (ha : S.VacUnder E0 v a) (hb : S.VacUnder E0 v b) :
    S.VacUnder E0 v (S.ic a b) := by
  have hna := S.vacUnder_neg hE0 ha
  apply S.ctx_impI
  have hcase : S.ProvCtx [S.ic a b, E0] (S.orC (S.nc a) b) :=
    S.ctx_impI (S.ctx_impE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_dne (S.ctx_mem List.mem_cons_self)))
  refine S.ctx_orE hcase ?_ ?_
  · have h1 : S.ProvCtx [S.nc a, S.ic a b, E0] (S.uc v (S.nc a)) :=
      S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hna) (S.ctx_mem List.mem_cons_self)
    have h2 : S.prov (S.ic (S.nc a) (S.ic a b)) :=
      S.pc_impI (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self))))
    exact S.ctx_impE (S.ctx_lift (S.uc_imp v h2)) h1
  · have h1 : S.ProvCtx [b, S.ic a b, E0] (S.uc v b) :=
      S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hb) (S.ctx_mem List.mem_cons_self)
    exact S.ctx_impE (S.ctx_lift (S.uc_imp v (S.pc_K b a))) h1

theorem vacUnder_and {E0 v a b : α} (hE0 : S.Vac v E0) (ha : S.VacUnder E0 v a) (hb : S.VacUnder E0 v b) :
    S.VacUnder E0 v (S.andC a b) := S.vacUnder_neg hE0 (S.vacUnder_ic hE0 ha (S.vacUnder_neg hE0 hb))

theorem vacUnder_uc {E0 v w a : α} (hE0 : S.Vac w E0) (ha : S.VacUnder E0 v a) : S.VacUnder E0 v (S.uc w a) := by
  have h1 : S.ProvCtx [E0] (S.ic (S.uc w a) (S.uc w (S.uc v a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.uc v a) w a)))
      (S.uc_gen_ctx w (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) ha)
  exact S.ctx_impI (S.ctx_impE (S.ctx_lift (S.ax_h2 a w v))
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h1) (S.ctx_mem List.mem_cons_self)))

theorem vacUnder_ex {E0 v w a : α} (hE0v : S.Vac v E0) (hE0w : S.Vac w E0) (ha : S.VacUnder E0 v a) :
    S.VacUnder E0 v (S.exC w a) := S.vacUnder_neg hE0v (S.vacUnder_uc hE0w (S.vacUnder_neg hE0v ha))

theorem vacUnder_of_iff {E0 v a b : α} (hE0 : S.Vac v E0)
    (h1 : S.ProvCtx [E0] (S.ic a b)) (h2 : S.ProvCtx [E0] (S.ic b a)) (ha : S.VacUnder E0 v a) :
    S.VacUnder E0 v b := by
  have huc : S.ProvCtx [E0] (S.ic (S.uc v a) (S.uc v b)) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 b v a)))
      (S.uc_gen_ctx v (fun x hx => by cases hx with | head => exact hE0 | tail _ h => cases h) h1)
  exact S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) huc)
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) ha)
      (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h2) (S.ctx_mem List.mem_cons_self))))

theorem ex_elim_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a c : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (hvacC : S.VacUnder E0 v c)
    (hex : S.ProvCtx (Γ ++ [E0]) (S.exC v a)) (hbody : S.ProvCtx (a :: (Γ ++ [E0])) c) :
    S.ProvCtx (Γ ++ [E0]) c := by
  apply S.ctx_byContra
  have hna : S.ProvCtx ((S.nc c :: Γ) ++ [E0]) (S.nc a) :=
    S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hbody))
  have huc : S.ProvCtx ((S.nc c :: Γ) ++ [E0]) (S.uc v (S.nc a)) :=
    S.uc_gen_under hE0 (fun x hx => by cases hx with | head => exact S.vacUnder_neg hE0 hvacC | tail _ h => exact hvac x h) hna
  exact S.ctx_notE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) hex) huc

theorem ex_imp_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a b : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (h : S.ProvCtx (a :: (Γ ++ [E0])) b) :
    S.ProvCtx (Γ ++ [E0]) (S.ic (S.exC v a) (S.exC v b)) := by
  apply S.ctx_impI; apply S.ctx_notI
  have hnb_imp : S.ProvCtx (Γ ++ [E0]) (S.ic (S.nc b) (S.nc a)) :=
    S.ctx_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
      (S.ctx_wk (fun x hx => by cases hx with | head => exact List.mem_cons_self | tail _ h' => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')) h)))
  have huc_imp : S.ProvCtx (Γ ++ [E0]) (S.ic (S.uc v (S.nc b)) (S.uc v (S.nc a))) :=
    S.ctx_impE (S.ctx_lift (S.mp (S.pc_Swap _ _ _) (S.ax_h6 (S.nc a) v (S.nc b))))
      (S.uc_gen_under hE0 hvac hnb_imp)
  exact S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) huc_imp) (S.ctx_mem List.mem_cons_self))

theorem uc_elim_under {E0 v : α} (hE0 : S.Vac v E0) {Γ : List α} {a : α}
    (hvac : ∀ g, g ∈ Γ → S.VacUnder E0 v g) (h : S.ProvCtx (Γ ++ [E0]) (S.uc v a)) :
    S.ProvCtx (Γ ++ [E0]) a := by
  induction Γ generalizing a with
  | nil =>
    have hcase : S.ProvCtx [S.ic E0 (S.uc v a)] (S.orC (S.nc E0) (S.uc v a)) :=
      S.ctx_impI (S.ctx_impE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_dne (S.ctx_mem List.mem_cons_self)))
    have hpull : S.prov (S.ic (S.ic E0 (S.uc v a)) (S.uc v (S.ic E0 a))) := by
      refine S.ctx_orE hcase ?_ ?_
      · have hne0 : S.prov (S.ic (S.nc E0) (S.uc v (S.nc E0))) := by
          have h1 : S.prov (S.ic (S.nc (S.uc v E0)) (S.nc E0)) :=
            S.pc_impI (S.ctx_notI (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
              (S.ctx_impE (S.ctx_lift hE0) (S.ctx_mem List.mem_cons_self))))
          have h2 : S.prov (S.ic (S.nc E0) (S.uc v (S.nc (S.uc v E0)))) :=
            S.pc_impI (S.ctx_byContra (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self))
              (S.ctx_impE (S.ctx_lift (S.ax_h1 E0 v)) (S.ctx_mem List.mem_cons_self))))
          exact S.pc_B_mp h2 (S.uc_imp v h1)
        have h3 : S.prov (S.ic (S.nc E0) (S.ic E0 a)) :=
          S.pc_impI (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self))))
        exact S.ctx_impE (S.ctx_lift (S.uc_imp v h3)) (S.ctx_impE (S.ctx_lift hne0) (S.ctx_mem List.mem_cons_self))
      · exact S.ctx_impE (S.ctx_lift (S.uc_imp v (S.pc_K a E0))) (S.ctx_mem List.mem_cons_self)
    exact S.uc_elim_prov v (S.mp hpull h)
  | cons g gs ih =>
    have h1 : S.ProvCtx (gs ++ [E0]) (S.ic g (S.uc v a)) := S.ctx_impI h
    have hng : S.VacUnder E0 v (S.nc g) := S.vacUnder_neg hE0 (hvac g List.mem_cons_self)
    have hpull : S.ProvCtx (gs ++ [E0]) (S.uc v (S.ic g a)) := by
      have hcase : S.ProvCtx (gs ++ [E0]) (S.orC (S.nc g) (S.uc v a)) :=
        S.ctx_impI (S.ctx_impE (S.ctx_wk (fun _ hx => List.mem_cons_of_mem _ hx) h1) (S.ctx_dne (S.ctx_mem List.mem_cons_self)))
      refine S.ctx_orE hcase ?_ ?_
      · have h2 : S.ProvCtx (S.nc g :: (gs ++ [E0])) (S.uc v (S.nc g)) :=
          S.ctx_impE (S.ctx_wk (fun x hx => by
            cases hx with | head => exact List.mem_cons_of_mem _ (List.mem_append_right gs List.mem_cons_self) | tail _ h' => cases h') hng)
            (S.ctx_mem List.mem_cons_self)
        have h3 : S.prov (S.ic (S.nc g) (S.ic g a)) :=
          S.pc_impI (S.ctx_impI (S.ctx_efq (S.ctx_notE (S.ctx_mem (List.mem_cons_of_mem _ List.mem_cons_self)) (S.ctx_mem List.mem_cons_self))))
        exact S.ctx_impE (S.ctx_lift (S.uc_imp v h3)) h2
      · exact S.ctx_impE (S.ctx_lift (S.uc_imp v (S.pc_K a g))) (S.ctx_mem List.mem_cons_self)
    exact S.ctx_impE_head (ih (fun x hx => hvac x (List.mem_cons_of_mem _ hx)) hpull)

end Ops
end HilbSys

/-! ### Part 2: `firstFresh`, `chi_rename_eq`, `rename_J_trans`, and Exact `N11`/`N12`/`BoxCode` Recurrence -/

private theorem freeIn_bound : ∀ (f : Formula) (k n : Nat), Bound f n → freeIn k f = true → k < n
  | .bot, _, _, _, h => by simp [freeIn] at h
  | .mem i j, k, _, ⟨hi, hj⟩, h => by
    simp only [freeIn, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> assumption
  | .eq i j, k, _, ⟨hi, hj⟩, h => by
    simp only [freeIn, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> assumption
  | .and a b, k, n, ⟨ha, hb⟩, h => by
    simp only [freeIn, Bool.or_eq_true] at h
    rcases h with h | h
    · exact freeIn_bound a k n ha h
    · exact freeIn_bound b k n hb h
  | .or a b, k, n, ⟨ha, hb⟩, h => by
    simp only [freeIn, Bool.or_eq_true] at h
    rcases h with h | h
    · exact freeIn_bound a k n ha h
    · exact freeIn_bound b k n hb h
  | .imp a b, k, n, ⟨ha, hb⟩, h => by
    simp only [freeIn, Bool.or_eq_true] at h
    rcases h with h | h
    · exact freeIn_bound a k n ha h
    · exact freeIn_bound b k n hb h
  | .all a, k, n, ha, h => Nat.lt_of_succ_lt_succ (freeIn_bound a (k + 1) (n + 1) ha h)
  | .ex a, k, n, ha, h => Nat.lt_of_succ_lt_succ (freeIn_bound a (k + 1) (n + 1) ha h)

private theorem freeIn_rename : ∀ (f : Formula) (r : Nat → Nat) (j : Nat),
    freeIn j (rename r f) = true ↔ ∃ i, freeIn i f = true ∧ r i = j
  | .bot, _, _ => by simp [rename, freeIn]
  | .mem a b, r, j => by
    simp only [rename, freeIn, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (h | h)
      · exact ⟨a, Or.inl rfl, h.symm⟩
      · exact ⟨b, Or.inr rfl, h.symm⟩
    · rintro ⟨i, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  | .eq a b, r, j => by
    simp only [rename, freeIn, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (h | h)
      · exact ⟨a, Or.inl rfl, h.symm⟩
      · exact ⟨b, Or.inr rfl, h.symm⟩
    · rintro ⟨i, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  | .and a b, r, j => by
    simp only [rename, freeIn, Bool.or_eq_true, freeIn_rename a, freeIn_rename b]
    constructor
    · rintro (⟨i, hi, hri⟩ | ⟨i, hi, hri⟩)
      · exact ⟨i, Or.inl hi, hri⟩
      · exact ⟨i, Or.inr hi, hri⟩
    · rintro ⟨i, hi | hi, hri⟩
      · exact Or.inl ⟨i, hi, hri⟩
      · exact Or.inr ⟨i, hi, hri⟩
  | .or a b, r, j => by
    simp only [rename, freeIn, Bool.or_eq_true, freeIn_rename a, freeIn_rename b]
    constructor
    · rintro (⟨i, hi, hri⟩ | ⟨i, hi, hri⟩)
      · exact ⟨i, Or.inl hi, hri⟩
      · exact ⟨i, Or.inr hi, hri⟩
    · rintro ⟨i, hi | hi, hri⟩
      · exact Or.inl ⟨i, hi, hri⟩
      · exact Or.inr ⟨i, hi, hri⟩
  | .imp a b, r, j => by
    simp only [rename, freeIn, Bool.or_eq_true, freeIn_rename a, freeIn_rename b]
    constructor
    · rintro (⟨i, hi, hri⟩ | ⟨i, hi, hri⟩)
      · exact ⟨i, Or.inl hi, hri⟩
      · exact ⟨i, Or.inr hi, hri⟩
    · rintro ⟨i, hi | hi, hri⟩
      · exact Or.inl ⟨i, hi, hri⟩
      · exact Or.inr ⟨i, hi, hri⟩
  | .all a, r, j => by
    simp only [rename, freeIn, freeIn_rename a]
    constructor
    · rintro ⟨i, hi, hri⟩
      cases i with
      | zero => simp [lift] at hri
      | succ k => exact ⟨k, hi, Nat.succ.inj hri⟩
    · rintro ⟨k, hk, hrk⟩
      exact ⟨k + 1, hk, by simp [lift, hrk]⟩
  | .ex a, r, j => by
    simp only [rename, freeIn, freeIn_rename a]
    constructor
    · rintro ⟨i, hi, hri⟩
      cases i with
      | zero => simp [lift] at hri
      | succ k => exact ⟨k, hi, Nat.succ.inj hri⟩
    · rintro ⟨k, hk, hrk⟩
      exact ⟨k + 1, hk, by simp [lift, hrk]⟩

private theorem mem_liveLabels_iff (env : List Nat) (f : Formula) (c : Nat) :
    c ∈ liveLabels env f ↔ ∃ i, i < env.length ∧ freeIn i f = true ∧ env.getD i 0 = c := by
  unfold liveLabels
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hsome⟩
    split at hsome
    · rename_i hf
      injection hsome with hc
      exact ⟨i, hi, hf, hc⟩
    · cases hsome
  · rintro ⟨i, hi, hf, hc⟩
    exact ⟨i, hi, by simp only [hf, ↓reduceIte, hc]⟩

private theorem firstFreshAux_ge (fuel cur : Nat) (used : List Nat) :
    cur ≤ firstFreshAux fuel cur used := by
  induction fuel generalizing cur with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    unfold firstFreshAux
    split
    · exact Nat.le_trans (Nat.le_succ _) (ih (cur + 1))
    · exact Nat.le_refl _

private theorem firstFreshAux_lt_mem (fuel cur : Nat) (used : List Nat) (c : Nat)
    (h1 : cur ≤ c) (h2 : c < firstFreshAux fuel cur used) : c ∈ used := by
  induction fuel generalizing cur with
  | zero => unfold firstFreshAux at h2; omega
  | succ k ih =>
    unfold firstFreshAux at h2
    split at h2
    · rename_i hmem
      by_cases hEq : c = cur
      · subst hEq; exact List.contains_iff_mem.mp hmem
      · exact ih (cur + 1) (by omega) h2
    · omega

private theorem not_subset_range_of_lt (cur n : Nat) (used : List Nat)
    (hlen : used.length < n) : ∃ c, cur ≤ c ∧ c < cur + n ∧ c ∉ used := by
  induction n generalizing cur used with
  | zero => omega
  | succ k ih =>
    by_cases hmem : cur ∈ used
    · let used' := used.filter (· != cur)
      have hsub : ∀ x, x ∈ used' → x ∈ used ∧ x ≠ cur := by
        intro x hx; simp only [used', List.mem_filter, bne_iff_ne] at hx; exact hx
      have hlen' : used'.length < used.length := by
        have hcount : ∀ (l : List Nat), cur ∈ l → (l.filter (· != cur)).length < l.length := by
          intro l hl
          induction l with
          | nil => cases hl
          | cons a as iha =>
            by_cases ha : a = cur
            · subst ha
              simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              exact Nat.lt_succ_of_le (List.length_filter_le _ _)
            · cases hl with
              | head => exact absurd rfl ha
              | tail _ htl =>
                have hb : (a != cur) = true := bne_iff_ne.mpr ha
                simp only [List.filter_cons, hb, ↓reduceIte, List.length_cons]
                exact Nat.succ_lt_succ (iha htl)
        exact hcount used hmem
      obtain ⟨c, hc1, hc2, hc3⟩ := ih (cur + 1) used' (by omega)
      refine ⟨c, by omega, by omega, fun h => hc3 ?_⟩
      simp only [used', List.mem_filter, bne_iff_ne]
      exact ⟨h, by omega⟩
    · exact ⟨cur, Nat.le_refl _, by omega, hmem⟩

private theorem firstFreshAux_not_mem (fuel cur : Nat) (used : List Nat)
    (hfuel : used.length < fuel) : firstFreshAux fuel cur used ∉ used := by
  have h1 : ∀ k c, (∃ x, c ≤ x ∧ x < c + k ∧ x ∉ used) → firstFreshAux k c used ∉ used := by
    intro k
    induction k with
    | zero => rintro c ⟨x, h1, h2, _⟩; omega
    | succ m ih =>
      rintro c ⟨x, hx1, hx2, hx3⟩
      unfold firstFreshAux
      split
      · rename_i hmem
        have hne : x ≠ c := fun h => hx3 (h ▸ List.contains_iff_mem.mp hmem)
        exact ih (c + 1) ⟨x, by omega, by omega, hx3⟩
      · rename_i hmem
        intro h; exact hmem (List.contains_iff_mem.mpr h)
  exact h1 fuel cur (not_subset_range_of_lt cur fuel used hfuel)

private theorem firstFresh_spec (used : List Nat) :
    10 ≤ firstFresh used ∧ firstFresh used ∉ used ∧ ∀ c, 10 ≤ c → c < firstFresh used → c ∈ used :=
  ⟨firstFreshAux_ge _ _ _, firstFreshAux_not_mem _ _ _ (Nat.lt_succ_self _),
   fun c h1 h2 => firstFreshAux_lt_mem _ _ _ c h1 h2⟩

private theorem firstFresh_eq_of_mem_iff {u1 u2 : List Nat} (h : ∀ c, c ∈ u1 ↔ c ∈ u2) :
    firstFresh u1 = firstFresh u2 := by
  have ⟨ha1, ha2, ha3⟩ := firstFresh_spec u1
  have ⟨hb1, hb2, hb3⟩ := firstFresh_spec u2
  by_cases hlt : firstFresh u1 < firstFresh u2
  · exact absurd ((h _).mpr (hb3 _ ha1 hlt)) ha2
  · by_cases hgt : firstFresh u2 < firstFresh u1
    · exact absurd ((h _).mp (ha3 _ hb1 hgt)) hb2
    · omega

private theorem firstFresh_eq_of_all_lt {used : List Nat} {v : Nat}
    (hv : 10 ≤ v) (hbelow : ∀ c, 10 ≤ c → c < v → c ∈ used) (hnot : v ∉ used) :
    firstFresh used = v := by
  have ⟨h1, h2, h3⟩ := firstFresh_spec used
  by_cases hlt : firstFresh used < v
  · exact absurd (hbelow _ h1 hlt) h2
  · by_cases hgt : v < firstFresh used
    · exact absurd (h3 _ hv hgt) hnot
    · omega

private theorem chi_rename_eq : ∀ (f : Formula) (env1 env2 : List Nat) (r : Nat → Nat),
    Bound f env1.length →
    (∀ i, i < env1.length → env2.getD (r i) 0 = env1.getD i 0) →
    (∀ i, i < env1.length → r i < env2.length) →
    chi env2 (rename r f) = chi env1 f
  | .bot, _, _, _, _, _, _ => rfl
  | .mem i j, env1, env2, r, ⟨hi, hj⟩, hget, _ => by
    simp only [rename, chi, hget i hi, hget j hj]
  | .eq i j, env1, env2, r, ⟨hi, hj⟩, hget, _ => by
    simp only [rename, chi, hget i hi, hget j hj]
  | .and a b, env1, env2, r, ⟨ha, hb⟩, hget, hr => by
    simp only [rename, chi, chi_rename_eq a env1 env2 r ha hget hr, chi_rename_eq b env1 env2 r hb hget hr]
  | .or a b, env1, env2, r, ⟨ha, hb⟩, hget, hr => by
    simp only [rename, chi, chi_rename_eq a env1 env2 r ha hget hr, chi_rename_eq b env1 env2 r hb hget hr]
  | .imp a b, env1, env2, r, ⟨ha, hb⟩, hget, hr => by
    simp only [rename, chi, chi_rename_eq a env1 env2 r ha hget hr, chi_rename_eq b env1 env2 r hb hget hr]
  | .all a, env1, env2, r, ha, hget, hr => by
    simp only [rename, chi]
    have hff : firstFresh (liveLabels env2 (.all (rename (lift r) a))) = firstFresh (liveLabels env1 (.all a)) := by
      apply firstFresh_eq_of_mem_iff
      intro c
      rw [mem_liveLabels_iff, mem_liveLabels_iff]
      change (∃ j, j < env2.length ∧ freeIn j (rename r (.all a)) = true ∧ env2.getD j 0 = c) ↔ _
      constructor
      · rintro ⟨j, _, hf, hj⟩
        obtain ⟨i, hfi, rfl⟩ := (freeIn_rename (.all a) r j).mp hf
        have hi : i < env1.length := freeIn_bound (.all a) i env1.length ha hfi
        exact ⟨i, hi, hfi, (hget i hi).symm.trans hj⟩
      · rintro ⟨i, hi, hfi, hc⟩
        exact ⟨r i, hr i hi, (freeIn_rename (.all a) r (r i)).mpr ⟨i, hfi, rfl⟩, (hget i hi).trans hc⟩
    rw [hff]
    congr 1
    apply chi_rename_eq a (firstFresh (liveLabels env1 (.all a)) :: env1) (firstFresh (liveLabels env1 (.all a)) :: env2) (lift r) ha
    · intro i hi
      cases i with
      | zero => rfl
      | succ k =>
        simp only [lift, List.getD_cons_succ]
        exact hget k (Nat.lt_of_succ_lt_succ hi)
    · intro i hi
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ k =>
        simp only [lift, List.length_cons]
        exact Nat.succ_lt_succ (hr k (Nat.lt_of_succ_lt_succ hi))
  | .ex a, env1, env2, r, ha, hget, hr => by
    simp only [rename, chi]
    have hff : firstFresh (liveLabels env2 (.ex (rename (lift r) a))) = firstFresh (liveLabels env1 (.ex a)) := by
      apply firstFresh_eq_of_mem_iff
      intro c
      rw [mem_liveLabels_iff, mem_liveLabels_iff]
      change (∃ j, j < env2.length ∧ freeIn j (rename r (.ex a)) = true ∧ env2.getD j 0 = c) ↔ _
      constructor
      · rintro ⟨j, _, hf, hj⟩
        obtain ⟨i, hfi, rfl⟩ := (freeIn_rename (.ex a) r j).mp hf
        have hi : i < env1.length := freeIn_bound (.ex a) i env1.length ha hfi
        exact ⟨i, hi, hfi, (hget i hi).symm.trans hj⟩
      · rintro ⟨i, hi, hfi, hc⟩
        exact ⟨r i, hr i hi, (freeIn_rename (.ex a) r (r i)).mpr ⟨i, hfi, rfl⟩, (hget i hi).trans hc⟩
    rw [hff]
    congr 1
    apply chi_rename_eq a (firstFresh (liveLabels env1 (.ex a)) :: env1) (firstFresh (liveLabels env1 (.ex a)) :: env2) (lift r) ha
    · intro i hi
      cases i with
      | zero => rfl
      | succ k =>
        simp only [lift, List.getD_cons_succ]
        exact hget k (Nat.lt_of_succ_lt_succ hi)
    · intro i hi
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ k =>
        simp only [lift, List.length_cons]
        exact Nat.succ_lt_succ (hr k (Nat.lt_of_succ_lt_succ hi))

/-! #### General `rename r` commutes with `J_trans` and `Bound` of `J_trans` -/

private theorem lift_add (r : Nat → Nat) (k : Nat) : lift r (k + 1) = r k + 1 := rfl

private theorem rename_fSing (r : Nat → Nat) (x s : Nat) :
    rename r (fSing x s) = fSing (r x) (r s) := by
  simp [fSing, fIff, rename, lift]

private theorem rename_fTag (r : Nat → Nat) (e x t : Nat) :
    rename r (fTag e x t) = fTag (r e) (r x) (r t) := by
  simp [fTag, fIff, rename, rename_fSing, lift]

private theorem rename_fMemE (r : Nat → Nat) (e x a : Nat) :
    rename r (fMemE e x a) = fMemE (r e) (r x) (r a) := by
  simp [fMemE, rename, rename_fTag, lift]

private theorem rename_fPairE (r : Nat → Nat) (e a b q : Nat) :
    rename r (fPairE e a b q) = fPairE (r e) (r a) (r b) (r q) := by
  simp [fPairE, fIff, rename, rename_fMemE, lift]

private theorem rename_fOPE (r : Nat → Nat) (e a b q : Nat) :
    rename r (fOPE e a b q) = fOPE (r e) (r a) (r b) (r q) := by
  simp [fOPE, rename, rename_fPairE, lift]

private theorem rename_fInRelE (r : Nat → Nat) (e r0 a b : Nat) :
    rename r (fInRelE e r0 a b) = fInRelE (r e) (r r0) (r a) (r b) := by
  simp [fInRelE, rename, rename_fOPE, rename_fMemE, lift]

private theorem rename_fIsBisim (r : Nat → Nat) (e r0 : Nat) :
    rename r (fIsBisim e r0) = fIsBisim (r e) (r r0) := by
  simp [fIsBisim, rename, rename_fInRelE, rename_fMemE, lift]

private theorem rename_fEqE (r : Nat → Nat) (e a b : Nat) :
    rename r (fEqE e a b) = fEqE (r e) (r a) (r b) := by
  simp [fEqE, rename, rename_fIsBisim, rename_fInRelE, lift]

private theorem rename_fMemNe (r : Nat → Nat) (e a b : Nat) :
    rename r (fMemNe e a b) = fMemNe (r e) (r a) (r b) := by
  simp [fMemNe, rename, rename_fEqE, rename_fMemE, lift]

private theorem rename_fIsTransE (r : Nat → Nat) (e t : Nat) :
    rename r (fIsTransE e t) = fIsTransE (r e) (r t) := by
  simp [fIsTransE, rename, rename_fMemE, lift]

private theorem rename_fDomE (r : Nat → Nat) (e x : Nat) :
    rename r (fDomE e x) = fDomE (r e) (r x) := by
  simp [fDomE, fNot, rename, rename_fIsTransE, rename_fMemE, lift]

private theorem rename_J_trans : ∀ (φ : Formula) (r : Nat → Nat) (e : Nat),
    rename r (J_trans e φ) = J_trans (r e) (rename r φ)
  | .bot, _, _ => rfl
  | .mem i j, r, e => by simp [J_trans, rename_fMemNe, rename]
  | .eq i j, r, e => by simp [J_trans, rename_fEqE, rename]
  | .and a b, r, e => by simp [J_trans, rename, rename_J_trans a, rename_J_trans b]
  | .or a b, r, e => by simp [J_trans, rename, rename_J_trans a, rename_J_trans b]
  | .imp a b, r, e => by simp [J_trans, rename, rename_J_trans a, rename_J_trans b]
  | .all a, r, e => by simp [J_trans, rename, rename_fDomE, rename_J_trans a, lift]
  | .ex a, r, e => by simp [J_trans, rename, rename_fDomE, rename_J_trans a, lift]

private theorem bound_fDomE (e x n : Nat) (he : e < n) (hx : x < n) : Bound (fDomE e x) n := by
  simp [fDomE, fIsTransE, fMemE, fTag, fSing, fIff, fNot, Bound]; omega

private theorem bound_fEqE (e a b n : Nat) (he : e < n) (ha : a < n) (hb : b < n) : Bound (fEqE e a b) n := by
  simp [fEqE, fIsBisim, fInRelE, fOPE, fPairE, fMemE, fTag, fSing, fIff, Bound]; omega

private theorem bound_fMemNe (e a b n : Nat) (he : e < n) (ha : a < n) (hb : b < n) : Bound (fMemNe e a b) n := by
  refine ⟨bound_fEqE _ _ _ _ (by omega) (by omega) (by omega), ?_⟩
  simp [fMemE, fTag, fSing, fIff, Bound]; omega

private theorem bound_J_trans : ∀ (φ : Formula) (e n : Nat),
    Bound φ n → e < n → Bound (J_trans e φ) n
  | .bot, _, _, _, _ => trivial
  | .mem i j, e, n, ⟨hi, hj⟩, he => bound_fMemNe e i j n he hi hj
  | .eq i j, e, n, ⟨hi, hj⟩, he => bound_fEqE e i j n he hi hj
  | .and a b, e, n, ⟨ha, hb⟩, he => ⟨bound_J_trans a e n ha he, bound_J_trans b e n hb he⟩
  | .or a b, e, n, ⟨ha, hb⟩, he => ⟨bound_J_trans a e n ha he, bound_J_trans b e n hb he⟩
  | .imp a b, e, n, ⟨ha, hb⟩, he => ⟨bound_J_trans a e n ha he, bound_J_trans b e n hb he⟩
  | .all a, e, n, ha, he => ⟨bound_fDomE (e + 1) 0 (n + 1) (by omega) (by omega), bound_J_trans a (e + 1) (n + 1) ha (by omega)⟩
  | .ex a, e, n, ha, he => ⟨bound_fDomE (e + 1) 0 (n + 1) (by omega) (by omega), bound_J_trans a (e + 1) (n + 1) ha (by omega)⟩

private theorem bound_mono : ∀ (f : Formula) {m n : Nat}, Bound f m → m ≤ n → Bound f n
  | .bot, _, _, _, _ => trivial
  | .mem _ _, _, _, ⟨h1, h2⟩, hle => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .eq _ _, _, _, ⟨h1, h2⟩, hle => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .and a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .or a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .imp a b, _, _, ⟨h1, h2⟩, hle => ⟨bound_mono a h1 hle, bound_mono b h2 hle⟩
  | .all a, _, _, h1, hle => bound_mono a h1 (Nat.succ_le_succ hle)
  | .ex a, _, _, h1, hle => bound_mono a h1 (Nat.succ_le_succ hle)

private theorem bound_rename : ∀ (f : Formula) (m n : Nat) (σ : Nat → Nat),
    Bound f m → (∀ i, i < m → σ i < n) → Bound (rename σ f) n
  | .bot, _, _, _, _, _ => trivial
  | .mem i j, _, _, _, ⟨h1, h2⟩, h => ⟨h i h1, h j h2⟩
  | .eq i j, _, _, _, ⟨h1, h2⟩, h => ⟨h i h1, h j h2⟩
  | .and a b, m, n, σ, ⟨h1, h2⟩, h => ⟨bound_rename a m n σ h1 h, bound_rename b m n σ h2 h⟩
  | .or a b, m, n, σ, ⟨h1, h2⟩, h => ⟨bound_rename a m n σ h1 h, bound_rename b m n σ h2 h⟩
  | .imp a b, m, n, σ, ⟨h1, h2⟩, h => ⟨bound_rename a m n σ h1 h, bound_rename b m n σ h2 h⟩
  | .all a, m, n, σ, h1, h =>
    bound_rename a (m + 1) (n + 1) (lift σ) h1 (fun i hi => by
      cases i with | zero => exact Nat.zero_lt_succ _ | succ k => exact Nat.succ_lt_succ (h k (Nat.lt_of_succ_lt_succ hi)))
  | .ex a, m, n, σ, h1, h =>
    bound_rename a (m + 1) (n + 1) (lift σ) h1 (fun i hi => by
      cases i with | zero => exact Nat.zero_lt_succ _ | succ k => exact Nat.succ_lt_succ (h k (Nat.lt_of_succ_lt_succ hi)))

private theorem rename_congr_bound : ∀ (f : Formula) (n : Nat) (σ τ : Nat → Nat),
    Bound f n → (∀ i, i < n → σ i = τ i) → rename σ f = rename τ f
  | .bot, _, _, _, _, _ => rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp [rename, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp [rename, h i hi, h j hj]
  | .and a b, n, σ, τ, ⟨ha, hb⟩, h => by simp [rename, rename_congr_bound a n σ τ ha h, rename_congr_bound b n σ τ hb h]
  | .or a b, n, σ, τ, ⟨ha, hb⟩, h => by simp [rename, rename_congr_bound a n σ τ ha h, rename_congr_bound b n σ τ hb h]
  | .imp a b, n, σ, τ, ⟨ha, hb⟩, h => by simp [rename, rename_congr_bound a n σ τ ha h, rename_congr_bound b n σ τ hb h]
  | .all a, n, σ, τ, ha, h => by
    simp only [rename]; congr 1
    exact rename_congr_bound a (n + 1) (lift σ) (lift τ) ha (fun i hi => by
      cases i with | zero => rfl | succ k => simp [lift, h k (Nat.lt_of_succ_lt_succ hi)])
  | .ex a, n, σ, τ, ha, h => by
    simp only [rename]; congr 1
    exact rename_congr_bound a (n + 1) (lift σ) (lift τ) ha (fun i hi => by
      cases i with | zero => rfl | succ k => simp [lift, h k (Nat.lt_of_succ_lt_succ hi)])

private theorem rename_id : ∀ f : Formula, rename id f = f
  | .bot => rfl
  | .mem _ _ => rfl
  | .eq _ _ => rfl
  | .and a b => by simp [rename, rename_id a, rename_id b]
  | .or a b => by simp [rename, rename_id a, rename_id b]
  | .imp a b => by simp [rename, rename_id a, rename_id b]
  | .all a => by
    have h : lift id = id := funext (fun i => by cases i <;> rfl)
    simp [rename, h, rename_id a]
  | .ex a => by
    have h : lift id = id := funext (fun i => by cases i <;> rfl)
    simp [rename, h, rename_id a]

/-! #### Exact `N11`, `N12`, and `BoxCode` Recurrence -/

private def C_empty : Nat := chi [10] (fEmpty 0)
private def D_lbl (v : Nat) : Nat := chi [v, 10] (fDomE 1 0)
private def Eq_lbl (v w : Nat) : Nat := chi [v, w, 10] (fEqE 2 0 1)
private def S_lbl (v w : Nat) : Nat := chi [v, w, 10] (J_trans 2 (fSucc 0 1))
private def C_prov : Nat := chi [11, 10] (J_trans 1 fArithProvC1Var)
private def N11 (k : Nat) : Nat := chi [11, 10] (J_trans 1 (fNum k 0))
private def N12 (k : Nat) : Nat := chi [12, 10] (J_trans 1 (fNum k 0))

private theorem bound_fNum_local : ∀ (k a n : Nat), a < n → Bound (fNum k a) n
  | 0, _, _, ha => by simp [fNum, fEmpty, fNot, Bound]; omega
  | k + 1, _, _, ha => ⟨bound_fNum_local k 0 _ (by omega), by simp [fSucc, fIff, Bound]; omega⟩

private theorem freeIn_fDomE_e (e x : Nat) : freeIn e (fDomE e x) = true := by
  simp [fDomE, fIsTransE, fMemE, fTag, fSing, fIff, fNot, freeIn]

private theorem freeIn_J_trans_fSucc_1 (e : Nat) : freeIn 1 (J_trans e (fSucc 0 1)) = true := by
  simp [fSucc, fIff, J_trans, fDomE, fMemNe, fEqE, fIsBisim, fInRelE, fOPE, fPairE, fMemE, fTag, fSing, fNot, freeIn]

private theorem chi_J_trans_drop1 (φ : Formula) (v w : Nat) (hb : Bound φ 1) :
    chi [v, w, 10] (J_trans 2 φ) = chi [v, 10] (J_trans 1 φ) := by
  let r : Nat → Nat := fun i => if i = 0 then 0 else 2
  have hren : rename r (J_trans 1 φ) = J_trans 2 φ := by
    rw [rename_J_trans]
    have h1 : rename r φ = φ := by
      have h2 := rename_congr_bound φ 1 r id hb (fun i hi => by
        cases i with | zero => simp [r] | succ _ => omega)
      rw [h2, rename_id]
    rw [h1]; rfl
  rw [← hren]
  exact chi_rename_eq (J_trans 1 φ) [v, 10] [v, w, 10] r
    (bound_J_trans φ 1 2 (bound_mono φ hb (by omega)) (by omega))
    (fun i hi => by match i with | 0 => rfl | 1 => rfl | _ + 2 => simp at hi; omega)
    (fun i hi => by match i with | 0 => simp [r] | 1 => simp [r] | _ + 2 => simp at hi; omega)

private theorem N11_succ (k : Nat) :
    N11 (k + 1) = ExC 12 (AndC (D_lbl 12) (AndC (N12 k) (S_lbl 12 11))) := by
  unfold N11
  change chi [11, 10] (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum k 0)) (J_trans 2 (fSucc 0 1))))) = _
  simp only [chi]
  have hlive : liveLabels [11, 10] (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum k 0)) (J_trans 2 (fSucc 0 1))))) = [11, 10] := by
    unfold liveLabels
    change List.filterMap _ [0, 1] = [11, 10]
    simp [freeIn, freeIn_fDomE_e, freeIn_J_trans_fSucc_1]
  rw [hlive]
  have hff : firstFresh [11, 10] = 12 := by decide
  rw [hff]
  have hD : chi [12, 11, 10] (fDomE 2 0) = D_lbl 12 := by
    let r : Nat → Nat := fun i => if i = 0 then 0 else 2
    have hren : rename r (fDomE 1 0) = fDomE 2 0 := by rw [rename_fDomE]; rfl
    rw [← hren]
    exact chi_rename_eq (fDomE 1 0) [12, 10] [12, 11, 10] r
      (bound_fDomE 1 0 2 (by omega) (by omega))
      (fun i hi => by match i with | 0 => rfl | 1 => rfl | _ + 2 => simp at hi; omega)
      (fun i hi => by match i with | 0 => simp [r] | 1 => simp [r] | _ + 2 => simp at hi; omega)
  have hN : chi [12, 11, 10] (J_trans 2 (fNum k 0)) = N12 k :=
    chi_J_trans_drop1 (fNum k 0) 12 11 (bound_fNum_local k 0 1 (by omega))
  rw [hD, hN]; rfl

private theorem N12_succ (k : Nat) :
    N12 (k + 1) = ExC 11 (AndC (D_lbl 11) (AndC (N11 k) (S_lbl 11 12))) := by
  unfold N12
  change chi [12, 10] (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum k 0)) (J_trans 2 (fSucc 0 1))))) = _
  simp only [chi]
  have hlive : liveLabels [12, 10] (.ex (.and (fDomE 2 0) (.and (J_trans 2 (fNum k 0)) (J_trans 2 (fSucc 0 1))))) = [12, 10] := by
    unfold liveLabels
    change List.filterMap _ [0, 1] = [12, 10]
    simp [freeIn, freeIn_fDomE_e, freeIn_J_trans_fSucc_1]
  rw [hlive]
  have hff : firstFresh [12, 10] = 11 := by decide
  rw [hff]
  have hD : chi [11, 12, 10] (fDomE 2 0) = D_lbl 11 := by
    let r : Nat → Nat := fun i => if i = 0 then 0 else 2
    have hren : rename r (fDomE 1 0) = fDomE 2 0 := by rw [rename_fDomE]; rfl
    rw [← hren]
    exact chi_rename_eq (fDomE 1 0) [11, 10] [11, 12, 10] r
      (bound_fDomE 1 0 2 (by omega) (by omega))
      (fun i hi => by match i with | 0 => rfl | 1 => rfl | _ + 2 => simp at hi; omega)
      (fun i hi => by match i with | 0 => simp [r] | 1 => simp [r] | _ + 2 => simp at hi; omega)
  have hN : chi [11, 12, 10] (J_trans 2 (fNum k 0)) = N11 k :=
    chi_J_trans_drop1 (fNum k 0) 11 12 (bound_fNum_local k 0 1 (by omega))
  rw [hD, hN]; rfl

private theorem chi0_kappa_box (n : Nat) :
    chi0 (kappa (.ex (.and (numForm n) fArithProvC1Var))) =
    Uc 10 (Ic C_empty (ExC 11 (AndC (D_lbl 11) (AndC (N11 n) C_prov)))) := by
  unfold chi0 kappa
  change chi [] (.all (.imp (fEmpty 0) (.ex (.and (fDomE 1 0) (.and (J_trans 1 (numForm n)) (J_trans 1 fArithProvC1Var)))))) = _
  simp only [chi]
  have hlive0 : liveLabels [] (.all (.imp (fEmpty 0) (.ex (.and (fDomE 1 0) (.and (J_trans 1 (numForm n)) (J_trans 1 fArithProvC1Var)))))) = [] := rfl
  rw [hlive0]
  have hff0 : firstFresh [] = 10 := by decide
  rw [hff0]
  have hlive1 : liveLabels [10] (.ex (.and (fDomE 1 0) (.and (J_trans 1 (numForm n)) (J_trans 1 fArithProvC1Var)))) = [10] := by
    unfold liveLabels
    change List.filterMap _ [0] = [10]
    simp [freeIn, freeIn_fDomE_e]
  rw [hlive1]
  have hff1 : firstFresh [10] = 11 := by decide
  rw [hff1]
  rfl

/-! ### Part 3A: `eqOn`, `envDown`, `NatV`/`hilbSysV`, Universal Vacuity `vac_chi`, and `zf_to_V_ctx` -/

private def envDown : Nat → List Nat
  | 0 => []
  | k + 1 => (10 + k) :: envDown k

private theorem envDown_length (k : Nat) : (envDown k).length = k := by
  induction k with | zero => rfl | succ m ih => simp [envDown, ih]

private theorem envDown_getD (k i : Nat) (hi : i < k) :
    (envDown k).getD i 0 = 10 + (k - 1 - i) := by
  induction k generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [envDown]
    | succ j =>
      simp only [envDown, List.getD_cons_succ]
      rw [ih j (by omega)]
      omega

private theorem mem_envDown_iff (k c : Nat) : c ∈ envDown k ↔ 10 ≤ c ∧ c < 10 + k := by
  induction k with
  | zero => simp [envDown]
  | succ m ih =>
    simp only [envDown, List.mem_cons, ih]
    omega

private def eqOn : List Nat → Formula
  | [] => .imp .bot .bot
  | i :: is => .and (.eq i i) (eqOn is)

private theorem freeIn_eqOn (L : List Nat) (i : Nat) :
    freeIn i (eqOn L) = true ↔ i ∈ L := by
  induction L with
  | nil => simp [eqOn, freeIn]
  | cons a as ih =>
    simp only [eqOn, freeIn, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]
    constructor
    · rintro ((rfl | rfl) | h)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr h

private theorem bound_eqOn (L : List Nat) (n : Nat) (h : ∀ i, i ∈ L → i < n) : Bound (eqOn L) n := by
  induction L with
  | nil => exact ⟨trivial, trivial⟩
  | cons a as ih =>
    exact ⟨⟨h a List.mem_cons_self, h a List.mem_cons_self⟩, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))⟩

private theorem bound_allPrefix (n : Nat) (f : Formula) : Bound (allPrefix n f) 0 ↔ Bound f n := by
  have aux : ∀ k m, Bound (allPrefix k f) m ↔ Bound f (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp [allPrefix]
    | succ k ih =>
      intro m
      simp only [allPrefix, Bound, ih (m + 1), show m + 1 + k = m + (k + 1) by omega]
  simpa using aux n 0

private theorem freeIn_allPrefix (k i : Nat) (f : Formula) :
    freeIn i (allPrefix k f) = freeIn (i + k) f := by
  induction k generalizing i with
  | zero => simp [allPrefix]
  | succ m ih => simp only [allPrefix, freeIn, ih (i + 1), show i + 1 + m = i + (m + 1) by omega]

private theorem shift_fixedRefl : shift fixedRefl = fixedRefl := rfl

private theorem nd_eqOn (L : List Nat) : ND (.seq [fixedRefl] (eqOn L)) := by
  induction L with
  | nil => exact ND.ii (ND.ctx List.mem_cons_self)
  | cons a as ih =>
    apply ND.ci _ ih
    have h := ND.allE a (ND.ctx (Γ := [fixedRefl]) List.mem_cons_self)
    exact h

private theorem nd_allPrefix_shift_inv {Γ : Context} (hsh : shiftContext Γ = Γ) :
    ∀ (n : Nat) (f : Formula), ND (.seq Γ f) → ND (.seq Γ (allPrefix n f))
  | 0, _, h => h
  | k + 1, f, h => ND.allI (by rw [hsh]; exact nd_allPrefix_shift_inv hsh k f h)

private theorem eval_rename {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (r : Nat → Nat) (s : Nat → V),
      eval E (rename r f) s ↔ eval E f (fun i => s (r i))
  | .bot, _, _ => Iff.rfl
  | .mem _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .and a b, r, s => and_congr (eval_rename E a r s) (eval_rename E b r s)
  | .or a b, r, s => or_congr (eval_rename E a r s) (eval_rename E b r s)
  | .imp a b, r, s => imp_congr (eval_rename E a r s) (eval_rename E b r s)
  | .all a, r, s =>
    forall_congr' fun x => by
      rw [eval_rename E a (lift r) (pushValue s x)]
      have h : (fun i => pushValue s x (lift r i)) = pushValue (fun i => s (r i)) x := by
        funext i; cases i <;> rfl
      rw [h]
  | .ex a, r, s =>
    exists_congr fun x => by
      rw [eval_rename E a (lift r) (pushValue s x)]
      have h : (fun i => pushValue s x (lift r i)) = pushValue (fun i => s (r i)) x := by
        funext i; cases i <;> rfl
      rw [h]

private theorem eval_allPrefix {V : Type} (E : V → V → Prop) :
    ∀ (n : Nat) (f : Formula),
      (∀ s : Nat → V, eval E f s) → ∀ s : Nat → V, eval E (allPrefix n f) s
  | 0, _, h, s => h s
  | k + 1, f, h, s => fun x => eval_allPrefix E k f h (pushValue s x)

private theorem eval_eqOn {V : Type} (E : V → V → Prop) (L : List Nat) (s : Nat → V) :
    eval E (eqOn L) s := by
  induction L with
  | nil => exact id
  | cons a as ih => exact ⟨rfl, ih⟩

private theorem chi_allPrefix_envDown (m : Nat) :
    ∀ (j : Nat) (ψ : Formula),
      (∀ i, i < j + m → freeIn i ψ = true) →
      chi (envDown j) (allPrefix m ψ) =
        (List.range m).foldr (fun t acc => Uc (10 + j + t) acc) (chi (envDown (j + m)) ψ) := by
  induction m with
  | zero => intro j ψ _; simp [allPrefix]
  | succ k ih =>
    intro j ψ hfree
    simp only [allPrefix, chi]
    have hff : firstFresh (liveLabels (envDown j) (.all (allPrefix k ψ))) = 10 + j := by
      apply firstFresh_eq_of_all_lt (by omega)
      · intro c hc1 hc2
        rw [mem_liveLabels_iff]
        let idx := j - 1 - (c - 10)
        refine ⟨idx, by rw [envDown_length]; omega, ?_, ?_⟩
        · rw [freeIn, freeIn_allPrefix]
          exact hfree (idx + 1 + k) (by omega)
        · rw [envDown_getD j idx (by omega)]; omega
      · intro hmem
        rw [mem_liveLabels_iff] at hmem
        obtain ⟨i, hi, _, hget⟩ := hmem
        rw [envDown_length] at hi
        rw [envDown_getD j i hi] at hget
        omega
    rw [hff]
    have hrec := ih (j + 1) ψ (by intro i hi; exact hfree i (by omega))
    change Uc (10 + j) (chi (envDown (j + 1)) (allPrefix k ψ)) = _
    rw [hrec]
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.foldr_cons, List.foldr_map]
    simp only [Nat.add_zero]
    congr 1
    have hfe : (fun x acc => Uc (10 + j + (x + 1)) acc) = (fun x acc => Uc (10 + (j + 1) + x) acc) := by
      funext x acc; congr 1; omega
    rw [hfe, show j + 1 + k = j + (k + 1) by omega]

private theorem freeIn_fEqE_ab (e a b : Nat) : freeIn a (fEqE e a b) = true ∧ freeIn b (fEqE e a b) = true := by
  simp [fEqE, fIsBisim, fInRelE, fOPE, fPairE, fMemE, fTag, fSing, fIff, freeIn]

private theorem freeIn_J_trans_eqOn (e : Nat) (L : List Nat) (i : Nat) (hi : i ∈ L) :
    freeIn i (J_trans e (eqOn L)) = true := by
  induction L with
  | nil => cases hi
  | cons a as ih =>
    cases hi with
    | head =>
      simp only [eqOn, J_trans, freeIn, Bool.or_eq_true]
      exact Or.inl (freeIn_fEqE_ab e i i).1
    | tail _ htl =>
      simp only [eqOn, J_trans, freeIn, Bool.or_eq_true]
      exact Or.inr (ih htl)

private theorem freeIn_J_trans_allPrefix_of : ∀ (d e i : Nat) (θ : Formula),
    freeIn (i + d) (J_trans (e + d) θ) = true → freeIn i (J_trans e (allPrefix d θ)) = true
  | 0, _, _, _, h => h
  | d + 1, e, i, θ, h => by
    simp only [allPrefix, J_trans, freeIn, Bool.or_eq_true]
    apply Or.inr
    exact freeIn_J_trans_allPrefix_of d (e + 1) (i + 1) θ (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using h)

private theorem chi_fDomE_envDown (k : Nat) :
    chi (envDown (k + 2)) (fDomE (k + 1) 0) = D_lbl (11 + k) := by
  let r : Nat → Nat := fun i => if i = 0 then 0 else k + 1
  have hren : rename r (fDomE 1 0) = fDomE (k + 1) 0 := by rw [rename_fDomE]; rfl
  rw [← hren]
  exact chi_rename_eq (fDomE 1 0) [11 + k, 10] (envDown (k + 2)) r
    (bound_fDomE 1 0 2 (by omega) (by omega))
    (fun i hi => by
      match i with
      | 0 => simp [r, envDown]; omega
      | 1 =>
        simp only [r, if_neg (by omega : (1 : Nat) ≠ 0)]
        rw [envDown_getD (k + 2) (k + 1) (by omega)]
        simp
      | _ + 2 => simp at hi; omega)
    (fun i hi => by
      match i with
      | 0 => simp [r, envDown_length]
      | 1 => simp [r, envDown_length]
      | _ + 2 => simp at hi; omega)

private theorem chi_J_trans_allPrefix_envDown (m : Nat) :
    ∀ (j : Nat) (ψ : Formula),
      (∀ i, i < j + m → freeIn i (J_trans (j + m) ψ) = true) →
      chi (envDown (j + 1)) (J_trans j (allPrefix m ψ)) =
        (List.range m).foldr (fun t acc => Uc (11 + j + t) (Ic (D_lbl (11 + j + t)) acc))
          (chi (envDown (j + m + 1)) (J_trans (j + m) ψ)) := by
  induction m with
  | zero => intro j ψ _; simp [allPrefix]
  | succ k ih =>
    intro j ψ hfree
    simp only [allPrefix, J_trans, chi]
    have hff : firstFresh (liveLabels (envDown (j + 1)) (.all (.imp (fDomE (j + 1) 0) (J_trans (j + 1) (allPrefix k ψ))))) = 11 + j := by
      apply firstFresh_eq_of_all_lt (by omega)
      · intro c hc1 hc2
        rw [mem_liveLabels_iff]
        let idx := j - (c - 10)
        refine ⟨idx, by rw [envDown_length]; omega, ?_, ?_⟩
        · by_cases h10 : c = 10
          · subst h10
            have hidx : idx = j := by omega
            rw [hidx]; simp only [freeIn, Bool.or_eq_true]
            exact Or.inl (freeIn_fDomE_e (j + 1) 0)
          · simp only [freeIn, Bool.or_eq_true]
            apply Or.inr
            exact freeIn_J_trans_allPrefix_of k (j + 1) (idx + 1) ψ
              (by
                rw [show j + 1 + k = j + (k + 1) by omega]
                exact hfree (idx + 1 + k) (by omega))
        · rw [envDown_getD (j + 1) idx (by omega)]; omega
      · intro hmem
        rw [mem_liveLabels_iff] at hmem
        obtain ⟨i, hi, _, hget⟩ := hmem
        rw [envDown_length] at hi
        rw [envDown_getD (j + 1) i hi] at hget
        omega
    rw [hff]
    have hstep : (11 + j) :: envDown (j + 1) = envDown (j + 2) := by
      simp only [envDown]; congr 1; omega
    rw [hstep, chi_fDomE_envDown j]
    have hrec := ih (j + 1) ψ (by
      intro i hi
      rw [show j + 1 + k = j + (k + 1) by omega]
      exact hfree i (by omega))
    rw [hrec]
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := List.range_succ_eq_map
    rw [hrange, List.foldr_cons, List.foldr_map]
    simp only [Nat.add_zero]
    have hfe : (fun x acc => Uc (11 + j + (x + 1)) (Ic (D_lbl (11 + j + (x + 1))) acc)) =
        (fun x acc => Uc (11 + (j + 1) + x) (Ic (D_lbl (11 + (j + 1) + x)) acc)) := by
      funext x acc
      have heq : 11 + j + (x + 1) = 11 + (j + 1) + x := by omega
      rw [heq]
    have hjk : j + 1 + k = j + (k + 1) := by omega
    rw [hfe, hjk]

private theorem chi0_kappa_allPrefix (m : Nat) (ψ : Formula)
    (hfree : ∀ i, i < m → freeIn i (J_trans m ψ) = true) :
    chi0 (kappa (allPrefix m ψ)) =
      Uc 10 (Ic C_empty
        ((List.range m).foldr (fun t acc => Uc (11 + t) (Ic (D_lbl (11 + t)) acc))
          (chi (envDown (m + 1)) (J_trans m ψ)))) := by
  unfold chi0 kappa
  simp only [chi]
  have hlive0 : liveLabels [] (.all (.imp (fEmpty 0) (J_trans 0 (allPrefix m ψ)))) = [] := rfl
  rw [hlive0]
  have hff0 : firstFresh [] = 10 := by decide
  rw [hff0]
  have h1 := chi_J_trans_allPrefix_envDown m 0 ψ (by simpa using hfree)
  simpa [envDown, C_empty] using congrArg (fun x => Uc 10 (Ic C_empty x)) h1

private theorem mem_le_foldr_max (L : List Nat) (b : Nat) : ∀ x, x ∈ L → x ≤ L.foldr max b := by
  induction L with
  | nil => intro _ h; cases h
  | cons a as ih =>
    intro x hx
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ htl => exact Nat.le_trans (ih x htl) (Nat.le_max_right _ _)

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by rw [List.mem_map] at hm; obtain ⟨b, hb, hfb⟩ := hm; exact h.1 (hinj b a hfb ▸ hb),
      nodup_map_inj hinj h.2⟩

private theorem nodup_filter_local {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    rw [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter_local p h.2⟩
    · exact nodup_filter_local p h.2

private theorem nodup_reverse_local {α : Type} : ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    have ih := nodup_reverse_local h.2
    have aux : ∀ (l1 : List α), l1.Nodup → a ∉ l1 → (l1 ++ [a]).Nodup := by
      intro l1
      induction l1 with
      | nil => intro _ _; exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
      | cons b bs ihb =>
        intro hb hna
        rw [List.nodup_cons] at hb
        rw [List.cons_append, List.nodup_cons]
        refine ⟨fun hm => ?_, ihb hb.2 (fun h => hna (List.mem_cons_of_mem _ h))⟩
        rw [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hb.1 hm
        · exact hna List.mem_cons_self
    exact aux as.reverse ih (fun hm => h.1 (List.mem_reverse.mp hm))

/-! #### `NatV`, `hilbSysV`, `vac_chi`, `ex_D_lbl`, and `zf_to_V_ctx` -/

section Sigma1Ctx

variable (V : Type) (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E)

private abbrev NatV := { x : V // NatObject E x }

include hNE hM

private theorem fArithProvC1Var_iff (s : Nat → V) :
    eval E fArithProvC1Var s ↔ InternalProvC E (s 0) :=
  (internal_calc_arith_sys V E hNE hM).1 s

private theorem omega_ind (n : Nat) (body : Formula) (hb : Bound body (n + 1)) (params : Nat → V)
    (h0 : ∀ z, Empty E z → eval E body (pushValue params z))
    (hs : ∀ k k', NatObject E k → Succ E k k' → eval E body (pushValue params k) → eval E body (pushValue params k'))
    (k : V) (hk : NatObject E k) : eval E body (pushValue params k) :=
  (internal_calc_arith_sys V E hNE hM).2.1 n body hb params h0 hs k hk

private theorem omega_strong_ind (n : Nat) (body : Formula) (hb : Bound body (n + 1)) (params : Nat → V)
    (hstep : ∀ k, NatObject E k → (∀ j, E j k → eval E body (pushValue params j)) → eval E body (pushValue params k))
    (k : V) (hk : NatObject E k) : eval E body (pushValue params k) :=
  (internal_calc_arith_sys V E hNE hM).2.2.1 n body hb params hstep k hk

private theorem nat_mem_nat {k j : V} (hk : NatObject E k) (hj : E j k) : NatObject E j :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.1.1 k j hk hj

private theorem nat_trans {k i j : V} (hk : NatObject E k) (hij : E i j) (hjk : E j k) : E i k :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.1.2.1 k i j hk hij hjk

private theorem nat_trich {a b : V} (ha : NatObject E a) (hb : NatObject E b) : E a b ∨ a = b ∨ E b a :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.1.2.2.1 a b ha hb

private theorem nat_zero_or_succ {k : V} (hk : NatObject E k) : Empty E k ∨ ∃ p, NatObject E p ∧ Succ E p k :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.1.2.2.2.1 k hk

private theorem nat_zero_le {a z : V} (ha : NatObject E a) (hz : Empty E z) : E z a ∨ z = a :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.1.2.2.2.2 a z ha hz

private theorem empty_uniq {z1 z2 : V} (h1 : Empty E z1) (h2 : Empty E z2) : z1 = z2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.1 z1 z2 h1 h2

private theorem succ_uniq {a b1 b2 : V} (h1 : Succ E a b1) (h2 : Succ E a b2) : b1 = b2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.1 a b1 b2 h1 h2

private theorem add_uniq {a b c1 c2 : V} (h1 : Add E a b c1) (h2 : Add E a b c2) : c1 = c2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.1 a b c1 c2 h1 h2

private theorem add_zero {a z : V} (ha : NatObject E a) (hz : Empty E z) : Add E a z a :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.1 a z ha hz

private theorem add_succ {a b c b' c' : V} (h : Add E a b c) (hb : Succ E b b') (hc : Succ E c c') : Add E a b' c' :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.1 a b c b' c' h hb hc

private theorem mul_uniq {a b c1 c2 : V} (h1 : Mul E a b c1) (h2 : Mul E a b c2) : c1 = c2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 a b c1 c2 h1 h2

private theorem mul_zero {a z : V} (ha : NatObject E a) (hz : Empty E z) : Mul E a z z :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 a z ha hz

private theorem mul_succ {a b p b' c : V} (h : Mul E a b p) (hb : Succ E b b') (hc : Add E p a c) : Mul E a b' c :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 a b p b' c h hb hc

private theorem cantor_uniq {a b z1 z2 : V} (h1 : Cantor E a b z1) (h2 : Cantor E a b z2) : z1 = z2 :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b z1 z2 h1 h2

private theorem functionOn_extend {k f y k' : V} (hk : NatObject E k) (hf : FunctionOn E f k) (hsk : Succ E k k') :
    ∃ f', FunctionOn E f' k' ∧ (∀ i v, E i k → (At E f' i v ↔ At E f i v)) ∧ At E f' k y :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k f y k' hk hf hsk

private noncomputable def numV (m : Nat) : NatV V E :=
  let h := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private theorem numV_spec (m : Nat) : Numeral E m (numV V E hNE hM m).val :=
  (Classical.choose_spec ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m)).2

private theorem numeral_uniq (m : Nat) {x y : V} (hx : Numeral E m x) (hy : Numeral E m y) : x = y :=
  (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m x y hx hy

private theorem numV_eq_of_numeral {m : Nat} {x : NatV V E} (hx : Numeral E m x.val) : x = numV V E hNE hM m :=
  Subtype.ext (numeral_uniq V E hNE hM m hx (numV_spec V E hNE hM m))

private noncomputable def icV (a b : NatV V E) : NatV V E :=
  let h := ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).1
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private theorem icV_spec (a b : NatV V E) : CalcIc E a.val b.val (icV V E hNE hM a b).val :=
  (Classical.choose_spec ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).1).2

private noncomputable def ucV (a b : NatV V E) : NatV V E :=
  let h := ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).2.1
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private theorem ucV_spec (a b : NatV V E) : CalcUc E a.val b.val (ucV V E hNE hM a b).val :=
  (Classical.choose_spec ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a.val b.val a.2 b.2).2.1).2

private noncomputable def ncV (a : NatV V E) : NatV V E := icV V E hNE hM a (numV V E hNE hM 1)

private theorem ncV_spec (a : NatV V E) : CalcNc E a.val (ncV V E hNE hM a).val :=
  ⟨(numV V E hNE hM 1).val, numV_spec V E hNE hM 1, icV_spec V E hNE hM a (numV V E hNE hM 1)⟩

private theorem calcIc_uniq {a b r1 r2 : V} (h1 : CalcIc E a b r1) (h2 : CalcIc E a b r2) : r1 = r2 := by
  obtain ⟨p1, f1, hp1, hf1, hm1⟩ := h1
  obtain ⟨p2, f2, hp2, hf2, hm2⟩ := h2
  have hp := cantor_uniq V E hNE hM hp1 hp2
  have hf := numeral_uniq V E hNE hM 4 hf1 hf2
  subst hp; subst hf
  exact mul_uniq V E hNE hM hm1 hm2

private theorem calcUc_uniq {a b r1 r2 : V} (h1 : CalcUc E a b r1) (h2 : CalcUc E a b r2) : r1 = r2 := by
  obtain ⟨p1, f1, q1, t1, hp1, hf1, hm1, ht1, ha1⟩ := h1
  obtain ⟨p2, f2, q2, t2, hp2, hf2, hm2, ht2, ha2⟩ := h2
  have hp := cantor_uniq V E hNE hM hp1 hp2
  have hf := numeral_uniq V E hNE hM 4 hf1 hf2
  subst hp; subst hf
  have hq := mul_uniq V E hNE hM hm1 hm2
  have ht := numeral_uniq V E hNE hM 2 ht1 ht2
  subst hq; subst ht
  exact add_uniq V E hNE hM ha1 ha2

private theorem icV_eq_of {a b r : NatV V E} (h : CalcIc E a.val b.val r.val) : icV V E hNE hM a b = r :=
  Subtype.ext (calcIc_uniq V E hNE hM (icV_spec V E hNE hM a b) h)

private theorem ucV_eq_of {a b r : NatV V E} (h : CalcUc E a.val b.val r.val) : ucV V E hNE hM a b = r :=
  Subtype.ext (calcUc_uniq V E hNE hM (ucV_spec V E hNE hM a b) h)

private theorem icV_num (a b : Nat) :
    icV V E hNE hM (numV V E hNE hM a) (numV V E hNE hM b) = numV V E hNE hM (Ic a b) :=
  icV_eq_of V E hNE hM
    ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b _ _ _
      (numV_spec V E hNE hM a) (numV_spec V E hNE hM b) (numV_spec V E hNE hM (Ic a b)))

private theorem ucV_num (a b : Nat) :
    ucV V E hNE hM (numV V E hNE hM a) (numV V E hNE hM b) = numV V E hNE hM (Uc a b) :=
  ucV_eq_of V E hNE hM
    ((internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a b _ _ _
      (numV_spec V E hNE hM a) (numV_spec V E hNE hM b) (numV_spec V E hNE hM (Uc a b)))

private noncomputable def hilbSysV : HilbSys (NatV V E) where
  zero := numV V E hNE hM 0
  one := numV V E hNE hM 1
  ic := icV V E hNE hM
  uc := ucV V E hNE hM
  prov := fun x => InternalProvC E x.val
  mp := fun {a b} h1 h2 => zf_beta_coding.2.2.1 V E hNE hM a.val b.val _ b.2 (icV_spec V E hNE hM a b) h1 h2
  gen := fun a {b} h => zf_beta_coding.2.2.2 V E hNE hM a.val b.val _ a.2 (ucV V E hNE hM a b).2 (ucV_spec V E hNE hM a b) h
  pc_K := fun a b =>
    (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.1 a.val b.val _ _ a.2 b.2
      (icV_spec V E hNE hM b a) (icV_spec V E hNE hM a _)
  pc_S := fun a b c =>
    (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.1 a.val b.val c.val _ _ _ _ _ _ a.2 b.2 c.2
      (icV_spec V E hNE hM b c) (icV_spec V E hNE hM a _)
      (icV_spec V E hNE hM a b) (icV_spec V E hNE hM a c)
      (icV_spec V E hNE hM _ _) (icV_spec V E hNE hM _ _)
  pc_Peirce := fun a b =>
    (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.2.1 a.val b.val _ _ _ a.2 b.2
      (icV_spec V E hNE hM a b) (icV_spec V E hNE hM _ a) (icV_spec V E hNE hM _ a)
  pc_efq := fun a =>
    (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.2.2.1 _ a.val _
      (numV_spec V E hNE hM 1) a.2 (icV_spec V E hNE hM (numV V E hNE hM 1) a)
  ax_h1 := fun x y =>
    zf_beta_coding.2.1 V E hNE hM _ (icV V E hNE hM _ x).2
      (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, x.2, y.2, _, _, _, _,
        ucV_spec V E hNE hM y x, ncV_spec V E hNE hM _,
        ucV_spec V E hNE hM y _, ncV_spec V E hNE hM _,
        icV_spec V E hNE hM _ x⟩)))
  ax_h2 := fun x y z =>
    zf_beta_coding.2.1 V E hNE hM _ (icV V E hNE hM _ _).2
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, z.val, x.2, y.2, z.2, _, _, _, _,
        ucV_spec V E hNE hM z x, ucV_spec V E hNE hM y _,
        ucV_spec V E hNE hM y x, ucV_spec V E hNE hM z _,
        icV_spec V E hNE hM _ _⟩))))
  ax_h6 := fun x y z =>
    zf_beta_coding.2.1 V E hNE hM _ (icV V E hNE hM _ _).2
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x.val, y.val, z.val, x.2, y.2, z.2, _, _, _, _, _,
        ucV_spec V E hNE hM y z, icV_spec V E hNE hM z x,
        ucV_spec V E hNE hM y _, ucV_spec V E hNE hM y x,
        icV_spec V E hNE hM _ _, icV_spec V E hNE hM _ _⟩))))))))
  uc_elim_prov := fun v {a} h =>
    (internal_calc_arith_sys V E hNE hM).2.2.2.2.2.2.2.2.2 v.val a.val _ v.2 a.2 (ucV_spec V E hNE hM v a) h

private theorem provCB_to_V {n : Nat} (h : ProvCB n) : (hilbSysV V E hNE hM).prov (numV V E hNE hM n) := by
  obtain ⟨x, hx, hpr⟩ := arith_provC_equiv.2.2.1 V E hNE hM n h
  have heq : x = (numV V E hNE hM n).val := numeral_uniq V E hNE hM n hx (numV_spec V E hNE hM n)
  change InternalProvC E (numV V E hNE hM n).val
  exact heq ▸ hpr

private theorem ncV_num (a : Nat) :
    (hilbSysV V E hNE hM).nc (numV V E hNE hM a) = numV V E hNE hM (Nc a) :=
  icV_num V E hNE hM a 1

private theorem andCV_num (a b : Nat) :
    (hilbSysV V E hNE hM).andC (numV V E hNE hM a) (numV V E hNE hM b) = numV V E hNE hM (AndC a b) := by
  dsimp only [HilbSys.andC, HilbSys.nc, hilbSysV]
  rw [icV_num, icV_num, icV_num]; rfl

private theorem exCV_num (v a : Nat) :
    (hilbSysV V E hNE hM).exC (numV V E hNE hM v) (numV V E hNE hM a) = numV V E hNE hM (ExC v a) := by
  dsimp only [HilbSys.exC, HilbSys.nc, hilbSysV]
  rw [icV_num, ucV_num, icV_num]; rfl

private theorem uc_elim_foldr_num (m j : Nat) (body : Nat)
    (h : (hilbSysV V E hNE hM).prov (numV V E hNE hM ((List.range m).foldr (fun t acc => Uc (10 + j + t) acc) body))) :
    (hilbSysV V E hNE hM).prov (numV V E hNE hM body) := by
  induction m generalizing j with
  | zero => exact h
  | succ k ih =>
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := List.range_succ_eq_map
    rw [hrange, List.foldr_cons, List.foldr_map] at h
    have hfe : (fun x acc => Uc (10 + j + (x + 1)) acc) = (fun x acc => Uc (10 + (j + 1) + x) acc) := by
      funext x acc; congr 1; omega
    rw [hfe] at h
    rw [← ucV_num V E hNE hM] at h
    exact ih (j + 1) ((hilbSysV V E hNE hM).uc_elim_prov _ h)

private theorem vac_chi (env : List Nat) (henv : ∀ x, x ∈ env → 10 ≤ x)
    (θ : Formula) (hθ : Bound θ env.length) (v : Nat) (hv : 10 ≤ v) (hvnot : v ∉ env) :
    (hilbSysV V E hNE hM).Vac (numV V E hNE hM v) (numV V E hNE hM (chi env θ)) := by
  let M : Nat := max v (env.foldr max 10)
  let N : Nat := M + 1 - 10
  have hM_ge : 10 ≤ M := Nat.le_trans hv (Nat.le_max_left _ _)
  have hN_eq : 10 + N = M + 1 := by omega
  have henv_le : ∀ x, x ∈ env → x ≤ env.foldr max 10 := mem_le_foldr_max env 10
  have henv_lt : ∀ x, x ∈ env → 10 ≤ x ∧ x < 10 + N := fun x hx => by
    have h1 := henv_le x hx
    have h2 : env.foldr max 10 ≤ M := Nat.le_max_right _ _
    exact ⟨henv x hx, by omega⟩
  have hv_lt : v < 10 + N := by
    have h2 : v ≤ M := Nat.le_max_left _ _
    omega
  let r : Nat → Nat := fun i => 10 + N - 1 - env.getD i 10
  let θ' : Formula := rename r θ
  have hget : ∀ i, i < env.length → (envDown N).getD (r i) 0 = env.getD i 0 := by
    intro i hi
    have hmem : env.getD i 0 ∈ env := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have hget10 : env.getD i 10 = env.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have ⟨hge, hlt⟩ := henv_lt _ hmem
    have hri : r i = 10 + N - 1 - env.getD i 0 := by dsimp only [r]; rw [hget10]
    rw [hri, envDown_getD N (10 + N - 1 - env.getD i 0) (by omega)]
    omega
  have hr : ∀ i, i < env.length → r i < (envDown N).length := by
    intro i hi
    have hmem : env.getD i 10 ∈ env := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
    have ⟨hge, hlt⟩ := henv_lt _ hmem
    rw [envDown_length]; simp only [r]; omega
  have hchiθ : chi (envDown N) θ' = chi env θ := chi_rename_eq θ env (envDown N) r hθ hget hr
  have hθ'_bound : Bound θ' N := bound_rename θ env.length N r hθ (fun i hi => by have := hr i hi; rw [envDown_length] at this; exact this)
  let L_all : List Nat := List.range N
  let L_below : List Nat := (List.range (v - 10)).map (fun t => 10 + N - 1 - (10 + t))
  have hLall_bound : Bound (eqOn L_all) N := bound_eqOn L_all N (fun i hi => List.mem_range.mp hi)
  have hLbel_bound : Bound (eqOn L_below) N := bound_eqOn L_below N (fun i hi => by
    rw [List.mem_map] at hi; obtain ⟨t, ht, rfl⟩ := hi; rw [List.mem_range] at ht; omega)
  let body : Formula := .imp (eqOn L_all) (.imp θ' (.all (.imp (shift (eqOn L_below)) (shift θ'))))
  let Φ : Formula := allPrefix N body
  have hΦ_closed : Closed Φ := by
    rw [Closed, bound_allPrefix]
    exact ⟨hLall_bound, hθ'_bound,
      bound_rename (eqOn L_below) N (N + 1) Nat.succ hLbel_bound (fun _ hi => Nat.succ_lt_succ hi),
      bound_rename θ' N (N + 1) Nat.succ hθ'_bound (fun _ hi => Nat.succ_lt_succ hi)⟩
  have hΦ_gate : GateProvable Φ := by
    refine ⟨[], (fun _ h => by cases h), ?_⟩
    apply nd_allPrefix_shift_inv rfl
    apply ND.ii; apply ND.ii; apply ND.allI; apply ND.ii
    exact ND.ctx (List.mem_cons_of_mem _ List.mem_cons_self)
  have hAll_closed : Closed (allPrefix N (eqOn L_all)) := (bound_allPrefix N _).mpr hLall_bound
  have hAll_gate : GateProvable (allPrefix N (eqOn L_all)) :=
    ⟨[fixedRefl], (fun q hq => by cases hq with | head => exact Or.inl rfl | tail _ h => cases h),
     nd_allPrefix_shift_inv (by simp [shiftContext, shift_fixedRefl]) N (eqOn L_all) (nd_eqOn L_all)⟩
  have hBel_closed : Closed (allPrefix N (.imp (eqOn L_all) (eqOn L_below))) :=
    (bound_allPrefix N _).mpr ⟨hLall_bound, hLbel_bound⟩
  have hBel_gate : GateProvable (allPrefix N (.imp (eqOn L_all) (eqOn L_below))) :=
    ⟨[fixedRefl], (fun q hq => by cases hq with | head => exact Or.inl rfl | tail _ h => cases h),
     nd_allPrefix_shift_inv (by simp [shiftContext, shift_fixedRefl]) N _ (ND.ii (ND.wk (fun _ hx => List.mem_cons_of_mem _ hx) (nd_eqOn L_below)))⟩
  have hΦ_prov := provCB_to_V V E hNE hM (provC_fol_and_gate_sent.2 Φ hΦ_closed hΦ_gate)
  have hAll_prov := provCB_to_V V E hNE hM (provC_fol_and_gate_sent.2 _ hAll_closed hAll_gate)
  have hBel_prov := provCB_to_V V E hNE hM (provC_fol_and_gate_sent.2 _ hBel_closed hBel_gate)
  have hchiΦ : chi0 Φ = (List.range N).foldr (fun t acc => Uc (10 + 0 + t) acc) (chi (envDown N) body) := by
    simpa [chi0, envDown] using chi_allPrefix_envDown N 0 body (fun i hi => by
      simp only [body, freeIn, Bool.or_eq_true]
      exact Or.inl ((freeIn_eqOn L_all i).mpr (List.mem_range.mpr (by omega))))
  have hchiAll : chi0 (allPrefix N (eqOn L_all)) =
      (List.range N).foldr (fun t acc => Uc (10 + 0 + t) acc) (chi (envDown N) (eqOn L_all)) := by
    simpa [chi0, envDown] using chi_allPrefix_envDown N 0 (eqOn L_all) (fun i hi =>
      (freeIn_eqOn L_all i).mpr (List.mem_range.mpr (by omega)))
  have hchiBel : chi0 (allPrefix N (.imp (eqOn L_all) (eqOn L_below))) =
      (List.range N).foldr (fun t acc => Uc (10 + 0 + t) acc) (chi (envDown N) (.imp (eqOn L_all) (eqOn L_below))) := by
    simpa [chi0, envDown] using chi_allPrefix_envDown N 0 (.imp (eqOn L_all) (eqOn L_below)) (fun i hi => by
      simp only [freeIn, Bool.or_eq_true]
      exact Or.inl ((freeIn_eqOn L_all i).mpr (List.mem_range.mpr (by omega))))
  rw [hchiΦ] at hΦ_prov
  rw [hchiAll] at hAll_prov
  rw [hchiBel] at hBel_prov
  have hbody := uc_elim_foldr_num V E hNE hM N 0 _ hΦ_prov
  have hall := uc_elim_foldr_num V E hNE hM N 0 _ hAll_prov
  have hbel_imp := uc_elim_foldr_num V E hNE hM N 0 _ hBel_prov
  simp only [chi] at hbel_imp
  rw [← icV_num V E hNE hM] at hbel_imp
  have hbel := (hilbSysV V E hNE hM).mp hbel_imp hall
  have hff_v : firstFresh (liveLabels (envDown N) (.all (.imp (shift (eqOn L_below)) (shift θ')))) = v := by
    apply firstFresh_eq_of_all_lt hv
    · intro c hc1 hc2
      rw [mem_liveLabels_iff]
      let idx := 10 + N - 1 - c
      refine ⟨idx, by rw [envDown_length]; omega, ?_, ?_⟩
      · simp only [freeIn, Bool.or_eq_true]
        apply Or.inl
        rw [shift, freeIn_rename]
        refine ⟨idx, (freeIn_eqOn L_below idx).mpr ?_, rfl⟩
        rw [List.mem_map]
        exact ⟨c - 10, List.mem_range.mpr (by omega), by omega⟩
      · rw [envDown_getD N idx (by omega)]; omega
    · intro hmem
      rw [mem_liveLabels_iff] at hmem
      obtain ⟨j, hj, hf, hgetj⟩ := hmem
      rw [envDown_length] at hj
      simp only [freeIn, Bool.or_eq_true] at hf
      rcases hf with hf | hf
      · rw [shift, freeIn_rename] at hf
        obtain ⟨k, hk, hkj⟩ := hf
        have hkEq : k = j := Nat.succ.inj hkj
        subst hkEq
        have hmemL := (freeIn_eqOn L_below k).mp hk
        rw [List.mem_map] at hmemL
        obtain ⟨t, ht, hkeq⟩ := hmemL
        rw [List.mem_range] at ht
        rw [envDown_getD N k hj] at hgetj
        omega
      · rw [shift, freeIn_rename] at hf
        obtain ⟨k, hk, hkj⟩ := hf
        have hkEq : k = j := Nat.succ.inj hkj
        subst hkEq
        obtain ⟨i, hfi, hri⟩ := (freeIn_rename θ r k).mp hk
        have hi : i < env.length := freeIn_bound θ i env.length hθ hfi
        have hgi := hget i hi
        rw [hri, hgetj] at hgi
        have hmem_env : env.getD i 0 ∈ env := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
        exact hvnot (hgi ▸ hmem_env)
  have hshift_bel : chi (v :: envDown N) (shift (eqOn L_below)) = chi (envDown N) (eqOn L_below) :=
    chi_rename_eq (eqOn L_below) (envDown N) (v :: envDown N) Nat.succ
      (by rw [envDown_length]; exact hLbel_bound)
      (fun i _ => rfl)
      (fun i hi => Nat.succ_lt_succ hi)
  have hshift_θ : chi (v :: envDown N) (shift θ') = chi env θ := by
    rw [← hchiθ]
    exact chi_rename_eq θ' (envDown N) (v :: envDown N) Nat.succ
      (by rw [envDown_length]; exact hθ'_bound)
      (fun i _ => rfl)
      (fun i hi => Nat.succ_lt_succ hi)
  simp only [body, chi] at hbody
  rw [hff_v, hshift_bel, hshift_θ, hchiθ] at hbody
  rw [← icV_num V E hNE hM, ← icV_num V E hNE hM, ← ucV_num V E hNE hM, ← icV_num V E hNE hM] at hbody
  have hstep1 := (hilbSysV V E hNE hM).mp hbody hall
  have hbel_uc := (hilbSysV V E hNE hM).gen (numV V E hNE hM v) hbel
  have hstrip := (hilbSysV V E hNE hM).mp ((hilbSysV V E hNE hM).ax_h6 (numV V E hNE hM (chi env θ)) (numV V E hNE hM v) (numV V E hNE hM (chi (envDown N) (eqOn L_below)))) hbel_uc
  exact (hilbSysV V E hNE hM).pc_B_mp hstep1 hstrip

private noncomputable def C_emptyV : NatV V E := numV V E hNE hM C_empty
private noncomputable def D_lblV (v : Nat) : NatV V E := numV V E hNE hM (D_lbl v)
private noncomputable def Eq_lblV (v w : Nat) : NatV V E := numV V E hNE hM (Eq_lbl v w)
private noncomputable def S_lblV (v w : Nat) : NatV V E := numV V E hNE hM (S_lbl v w)
private noncomputable def C_provV : NatV V E := numV V E hNE hM C_prov

private theorem vac_C_empty (v : Nat) (hv : 11 ≤ v) :
    (hilbSysV V E hNE hM).Vac (numV V E hNE hM v) (C_emptyV V E hNE hM) :=
  vac_chi V E hNE hM [10] (fun x hx => by cases hx with | head => omega | tail _ h => cases h)
    (fEmpty 0) (by simp [fEmpty, fNot, Bound]) v (by omega) (by simp; omega)

private theorem vac_D_lbl (v w : Nat) (hv : 11 ≤ v) (hw : 11 ≤ w) (hne : v ≠ w) :
    (hilbSysV V E hNE hM).Vac (numV V E hNE hM v) (D_lblV V E hNE hM w) :=
  vac_chi V E hNE hM [w, 10] (fun x hx => by
    cases hx with | head => omega | tail _ h => cases h with | head => omega | tail _ h' => cases h')
    (fDomE 1 0) (bound_fDomE 1 0 2 (by omega) (by omega)) v (by omega) (by simp [hne]; omega)

private theorem vac_to_vacUnder {v a : NatV V E} (h : (hilbSysV V E hNE hM).Vac v a) :
    (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) v a :=
  (hilbSysV V E hNE hM).ctx_lift h

private theorem uc_elim_kappa_foldr (m j : Nat) (Γ : List (NatV V E)) (body : Nat)
    (hΓ : ∀ g, g ∈ Γ → ∀ t, t < m → (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM (11 + j + t)) g)
    (h : (hilbSysV V E hNE hM).ProvCtx (Γ ++ [C_emptyV V E hNE hM])
      (numV V E hNE hM ((List.range m).foldr (fun t acc => Uc (11 + j + t) (Ic (D_lbl (11 + j + t)) acc)) body))) :
    (hilbSysV V E hNE hM).ProvCtx (((List.range m).reverse.map (fun t => D_lblV V E hNE hM (11 + j + t)) ++ Γ) ++ [C_emptyV V E hNE hM])
      (numV V E hNE hM body) := by
  induction m generalizing j Γ with
  | zero => simpa using h
  | succ k ih =>
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := List.range_succ_eq_map
    rw [hrange, List.foldr_cons, List.foldr_map] at h
    have hfe : (fun x acc => Uc (11 + j + (x + 1)) (Ic (D_lbl (11 + j + (x + 1))) acc)) =
        (fun x acc => Uc (11 + (j + 1) + x) (Ic (D_lbl (11 + (j + 1) + x)) acc)) := by
      funext x acc
      have heq : 11 + j + (x + 1) = 11 + (j + 1) + x := by omega
      rw [heq]
    rw [hfe] at h
    simp only [Nat.add_zero] at h
    rw [← ucV_num V E hNE hM, ← icV_num V E hNE hM] at h
    have h1 := (hilbSysV V E hNE hM).uc_elim_under (vac_C_empty V E hNE hM (11 + j) (by omega))
      (fun g hg => hΓ g hg 0 (Nat.zero_lt_succ k)) h
    have h2 : (hilbSysV V E hNE hM).ProvCtx ((D_lblV V E hNE hM (11 + j) :: Γ) ++ [C_emptyV V E hNE hM])
        (numV V E hNE hM ((List.range k).foldr (fun t acc => Uc (11 + (j + 1) + t) (Ic (D_lbl (11 + (j + 1) + t)) acc)) body)) :=
      (hilbSysV V E hNE hM).ctx_impE_head h1
    have h3 := ih (j + 1) (D_lblV V E hNE hM (11 + j) :: Γ)
      (fun g hg t ht => by
        cases hg with
        | head => exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM (11 + (j + 1) + t) (11 + j) (by omega) (by omega) (by omega))
        | tail _ htl =>
          have heq : 11 + (j + 1) + t = 11 + j + (t + 1) := by omega
          rw [heq]; exact hΓ g htl (t + 1) (Nat.succ_lt_succ ht))
      h2
    have hrev : (List.range (k + 1)).reverse.map (fun t => D_lblV V E hNE hM (11 + j + t)) =
        (List.range k).reverse.map (fun t => D_lblV V E hNE hM (11 + (j + 1) + t)) ++ [D_lblV V E hNE hM (11 + j)] := by
      have hfn : (fun t => D_lblV V E hNE hM (11 + j + (t + 1))) = (fun t => D_lblV V E hNE hM (11 + (j + 1) + t)) := by
        funext t
        have heq : 11 + j + (t + 1) = 11 + (j + 1) + t := by omega
        rw [heq]
      rw [hrange, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.map_reverse, List.map_map]
      simp only [Nat.add_zero]
      rw [← List.map_reverse]
      change List.map (fun t => D_lblV V E hNE hM (11 + j + (t + 1))) (List.range k).reverse ++ _ = _
      rw [hfn]
    rw [hrev]
    simp only [List.append_assoc, List.singleton_append]
    exact (hilbSysV V E hNE hM).ctx_wk (fun x hx => by
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with (hx | rfl | hx) | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr hx))
      · exact Or.inr (Or.inr hx)) h3

private theorem zf_allPrefix_to_V (m : Nat) (ψ : Formula)
    (hb : Bound ψ m)
    (hfree : ∀ i, i < m → freeIn i (J_trans m ψ) = true)
    (hvalid : ∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' ψ s) :
    (hilbSysV V E hNE hM).ProvCtx
      ((List.range m).reverse.map (fun t => D_lblV V E hNE hM (11 + t)) ++ [C_emptyV V E hNE hM])
      (numV V E hNE hM (chi (envDown (m + 1)) (J_trans m ψ))) := by
  have hcl : Closed (allPrefix m ψ) := (bound_allPrefix m ψ).mpr hb
  have hpr : Provable (allPrefix m ψ) :=
    provC_box_diag.1 (allPrefix m ψ) hcl (fun V' E' hNE' hM' s => eval_allPrefix E' m ψ (hvalid V' E' hNE' hM') s)
  have hcb := provCB_to_V V E hNE hM (gate_model_absorption.1 (allPrefix m ψ) hcl hpr)
  rw [chi0_kappa_allPrefix m ψ hfree, ← ucV_num V E hNE hM, ← icV_num V E hNE hM] at hcb
  have h1 : (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM]
      (numV V E hNE hM ((List.range m).foldr (fun t acc => Uc (11 + t) (Ic (D_lbl (11 + t)) acc))
        (chi (envDown (m + 1)) (J_trans m ψ)))) :=
    (hilbSysV V E hNE hM).uc_elim_prov _ hcb
  simpa using uc_elim_kappa_foldr V E hNE hM m 0 [] (chi (envDown (m + 1)) (J_trans m ψ))
    (fun _ h => by cases h) h1

private theorem ex_D_lbl_aux : ∀ (k : Nat), ∀ (t : Nat), t ≤ k →
    (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM (11 + t)) (D_lblV V E hNE hM (11 + t))) := by
  intro k
  induction k with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    have hcl : Closed (.ex (.eq 0 0)) := ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
    have hpr : Provable (.ex (.eq 0 0)) :=
      provC_box_diag.1 _ hcl (fun V' E' hNE' _ s => let ⟨x⟩ := hNE'; ⟨x, rfl⟩)
    have hcb := provCB_to_V V E hNE hM (gate_model_absorption.1 _ hcl hpr)
    have hchi : chi0 (kappa (.ex (.eq 0 0))) = Uc 10 (Ic C_empty (ExC 11 (AndC (D_lbl 11) (Eq_lbl 11 11)))) := by
      unfold chi0 kappa
      change chi [] (.all (.imp (fEmpty 0) (.ex (.and (fDomE 1 0) (fEqE 1 0 0))))) = _
      simp only [chi]
      have h0 : liveLabels [] (.all (.imp (fEmpty 0) (.ex (.and (fDomE 1 0) (fEqE 1 0 0))))) = [] := rfl
      rw [h0]
      have hf0 : firstFresh [] = 10 := by decide
      rw [hf0]
      have h1 : liveLabels [10] (.ex (.and (fDomE 1 0) (fEqE 1 0 0))) = [10] := by
        unfold liveLabels; change List.filterMap _ [0] = [10]; simp [freeIn, freeIn_fDomE_e]
      rw [h1]
      have hf1 : firstFresh [10] = 11 := by decide
      rw [hf1]
      have hEq : chi [11, 10] (fEqE 1 0 0) = Eq_lbl 11 11 := by
        let r : Nat → Nat := fun i => if i = 0 then 0 else if i = 1 then 0 else 1
        have hren : rename r (fEqE 2 0 1) = fEqE 1 0 0 := by rw [rename_fEqE]; rfl
        rw [← hren]
        exact chi_rename_eq (fEqE 2 0 1) [11, 11, 10] [11, 10] r
          (bound_fEqE 2 0 1 3 (by omega) (by omega) (by omega))
          (fun i hi => by match i with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => simp at hi; omega)
          (fun i hi => by match i with | 0 => simp [r] | 1 => simp [r] | 2 => simp [r] | _ + 3 => simp at hi; omega)
      rw [hEq]; rfl
    rw [hchi, ← ucV_num V E hNE hM, ← icV_num V E hNE hM, ← exCV_num V E hNE hM, ← andCV_num V E hNE hM] at hcb
    have h1 := (hilbSysV V E hNE hM).uc_elim_prov _ hcb
    have h2 := (hilbSysV V E hNE hM).ex_imp_under (E0 := C_emptyV V E hNE hM) (v := numV V E hNE hM 11)
      (vac_C_empty V E hNE hM 11 (by omega)) (Γ := []) (a := (hilbSysV V E hNE hM).andC (D_lblV V E hNE hM 11) (Eq_lblV V E hNE hM 11 11))
      (b := D_lblV V E hNE hM 11) (fun _ h => by cases h)
      ((hilbSysV V E hNE hM).ctx_andE1 ((hilbSysV V E hNE hM).ctx_mem List.mem_cons_self))
    exact (hilbSysV V E hNE hM).ctx_impE h2 h1
  | succ m ih =>
    intro t ht
    by_cases hle : t ≤ m
    · exact ih t hle
    · have hteq : t = m + 1 := by omega
      subst hteq
      let ψ : Formula := .ex (.and (shift (eqOn (List.range (m + 1)))) (.eq 0 0))
      have hψ_bound : Bound ψ (m + 1) :=
        ⟨bound_rename (eqOn (List.range (m + 1))) (m + 1) (m + 2) Nat.succ
          (bound_eqOn _ _ (fun i hi => List.mem_range.mp hi)) (fun _ hi => Nat.succ_lt_succ hi),
         ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩⟩
      have hψ_free : ∀ i, i < m + 1 → freeIn i (J_trans (m + 1) ψ) = true := by
        intro i hi
        simp only [ψ, J_trans, freeIn, Bool.or_eq_true]
        apply Or.inr; apply Or.inl
        have hsh : J_trans (m + 2) (shift (eqOn (List.range (m + 1)))) = rename Nat.succ (J_trans (m + 1) (eqOn (List.range (m + 1)))) :=
          (rename_J_trans (eqOn (List.range (m + 1))) Nat.succ (m + 1)).symm
        rw [hsh, freeIn_rename]
        exact ⟨i, freeIn_J_trans_eqOn (m + 1) (List.range (m + 1)) i (List.mem_range.mpr hi), rfl⟩
      have hvalid : ∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' ψ s := by
        intro V' E' ⟨x⟩ _ s
        refine ⟨x, ?_, rfl⟩
        rw [shift, eval_rename]; exact eval_eqOn E' _ _
      have hraw := zf_allPrefix_to_V V E hNE hM (m + 1) ψ hψ_bound hψ_free hvalid
      have hff : firstFresh (liveLabels (envDown (m + 2)) (J_trans (m + 1) ψ)) = 11 + (m + 1) := by
        apply firstFresh_eq_of_all_lt (by omega)
        · intro c hc1 hc2
          rw [mem_liveLabels_iff]
          let idx := m + 1 - (c - 10)
          refine ⟨idx, by rw [envDown_length]; omega, ?_, ?_⟩
          · by_cases h10 : c = 10
            · subst h10
              have hidx : idx = m + 1 := by omega
              rw [hidx]; simp only [ψ, J_trans, freeIn, Bool.or_eq_true]
              exact Or.inl (freeIn_fDomE_e (m + 2) 0)
            · exact hψ_free idx (by omega)
          · rw [envDown_getD (m + 2) idx (by omega)]; omega
        · intro hmem
          rw [mem_liveLabels_iff] at hmem
          obtain ⟨i, hi, _, hget⟩ := hmem
          rw [envDown_length] at hi
          rw [envDown_getD (m + 2) i hi] at hget
          omega
      have hchi_ψ : chi (envDown (m + 2)) (J_trans (m + 1) ψ) =
          ExC (11 + (m + 1)) (AndC (D_lbl (11 + (m + 1)))
            (chi (envDown (m + 3)) (J_trans (m + 2) (.and (shift (eqOn (List.range (m + 1)))) (.eq 0 0))))) := by
        change ExC (firstFresh (liveLabels (envDown (m + 2)) (J_trans (m + 1) ψ)))
          (chi (firstFresh (liveLabels (envDown (m + 2)) (J_trans (m + 1) ψ)) :: envDown (m + 2))
            (.and (fDomE (m + 2) 0) (J_trans (m + 2) (.and (shift (eqOn (List.range (m + 1)))) (.eq 0 0))))) = _
        rw [hff]
        have hcons : (11 + (m + 1)) :: envDown (m + 2) = envDown (m + 3) := by
          simp only [envDown]; congr 1; omega
        rw [hcons]; simp only [chi]; rw [chi_fDomE_envDown (m + 1)]
      rw [hchi_ψ, ← exCV_num V E hNE hM, ← andCV_num V E hNE hM] at hraw
      let target := (hilbSysV V E hNE hM).exC (numV V E hNE hM (11 + (m + 1))) (D_lblV V E hNE hM (11 + (m + 1)))
      have hEx : (hilbSysV V E hNE hM).ProvCtx
          ((List.range (m + 1)).reverse.map (fun t => D_lblV V E hNE hM (11 + t)) ++ [C_emptyV V E hNE hM]) target := by
        refine (hilbSysV V E hNE hM).ctx_impE ?_ hraw
        exact (hilbSysV V E hNE hM).ex_imp_under (E0 := C_emptyV V E hNE hM)
          (v := numV V E hNE hM (11 + (m + 1))) (vac_C_empty V E hNE hM (11 + (m + 1)) (by omega))
          (Γ := (List.range (m + 1)).reverse.map (fun t => D_lblV V E hNE hM (11 + t)))
          (fun g hg => by
            rw [List.mem_map] at hg
            obtain ⟨t', ht', rfl⟩ := hg
            rw [List.mem_reverse, List.mem_range] at ht'
            exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM (11 + (m + 1)) (11 + t') (by omega) (by omega) (by omega)))
          ((hilbSysV V E hNE hM).ctx_andE1 ((hilbSysV V E hNE hM).ctx_mem List.mem_cons_self))
      have helim : ∀ (L : List Nat), L.Nodup → (∀ u, u ∈ L → u ≤ m) →
          (hilbSysV V E hNE hM).ProvCtx (L.map (fun u => D_lblV V E hNE hM (11 + u)) ++ [C_emptyV V E hNE hM]) target →
          (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM] target := by
        intro L
        induction L with
        | nil => intro _ _ h; exact h
        | cons u us ihL =>
          intro hnd hleL hctx
          rw [List.nodup_cons] at hnd
          have hu : u ≤ m := hleL u List.mem_cons_self
          have hvT : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM (11 + u)) target :=
            (hilbSysV V E hNE hM).vacUnder_ex (vac_C_empty V E hNE hM (11 + u) (by omega))
              (vac_C_empty V E hNE hM (11 + (m + 1)) (by omega))
              (vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM (11 + u) (11 + (m + 1)) (by omega) (by omega) (by omega)))
          have hstep := (hilbSysV V E hNE hM).ex_elim_under
            (E0 := C_emptyV V E hNE hM) (v := numV V E hNE hM (11 + u))
            (vac_C_empty V E hNE hM (11 + u) (by omega))
            (Γ := us.map (fun u' => D_lblV V E hNE hM (11 + u')))
            (fun g hg => by
              rw [List.mem_map] at hg
              obtain ⟨u', hu', rfl⟩ := hg
              have hne : u ≠ u' := fun h => hnd.1 (h ▸ hu')
              exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM (11 + u) (11 + u') (by omega) (by omega) (by omega)))
            hvT
            ((hilbSysV V E hNE hM).ctx_wk (fun x hx => by
              cases hx with | head => exact List.mem_append_right _ List.mem_cons_self | tail _ h => cases h) (ih u hu))
            hctx
          exact ihL hnd.2 (fun u' hu' => hleL u' (List.mem_cons_of_mem _ hu')) hstep
      exact helim (List.range (m + 1)).reverse
        (nodup_reverse_local List.nodup_range)
        (fun u hu => by rw [List.mem_reverse, List.mem_range] at hu; omega)
        hEx

private theorem ex_D_lbl (w : Nat) (hw : 11 ≤ w) :
    (hilbSysV V E hNE hM).ProvCtx [C_emptyV V E hNE hM]
      ((hilbSysV V E hNE hM).exC (numV V E hNE hM w) (D_lblV V E hNE hM w)) := by
  simpa [show 11 + (w - 11) = w by omega] using ex_D_lbl_aux V E hNE hM (w - 11) (w - 11) (Nat.le_refl _)

private theorem elim_unused_D (keep drop : List Nat) (a : NatV V E)
    (hkeep : ∀ x, x ∈ keep → 11 ≤ x)
    (hdrop : ∀ x, x ∈ drop → 11 ≤ x)
    (hnd : drop.Nodup)
    (hdisj : ∀ x, x ∈ drop → x ∉ keep)
    (hvacA : ∀ x, x ∈ drop → (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM x) a)
    (h : (hilbSysV V E hNE hM).ProvCtx ((drop.map (D_lblV V E hNE hM) ++ keep.map (D_lblV V E hNE hM)) ++ [C_emptyV V E hNE hM]) a) :
    (hilbSysV V E hNE hM).ProvCtx (keep.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM]) a := by
  induction drop with
  | nil => simpa using h
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    have hu11 : 11 ≤ u := hdrop u List.mem_cons_self
    have hstep := (hilbSysV V E hNE hM).ex_elim_under
      (E0 := C_emptyV V E hNE hM) (v := numV V E hNE hM u)
      (vac_C_empty V E hNE hM u hu11)
      (Γ := us.map (D_lblV V E hNE hM) ++ keep.map (D_lblV V E hNE hM))
      (fun g hg => by
        rw [List.mem_append, List.mem_map, List.mem_map] at hg
        rcases hg with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · have hne : u ≠ w := fun he => hnd.1 (he ▸ hw)
          exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM u w hu11 (hdrop w (List.mem_cons_of_mem _ hw)) hne)
        · have hne : u ≠ w := fun he => hdisj u List.mem_cons_self (he ▸ hw)
          exact vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM u w hu11 (hkeep w hw) hne))
      (hvacA u List.mem_cons_self)
      ((hilbSysV V E hNE hM).ctx_wk (fun x hx => by
        cases hx with | head => exact List.mem_append_right _ List.mem_cons_self | tail _ h => cases h)
        (ex_D_lbl V E hNE hM u hu11))
      h
    exact ih (fun x hx => hdrop x (List.mem_cons_of_mem _ hx)) hnd.2
      (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))
      (fun x hx => hvacA x (List.mem_cons_of_mem _ hx)) hstep

private theorem zf_to_V_ctx (env : List Nat) (henv : ∀ x, x ∈ env → 11 ≤ x)
    (φ : Formula) (hφ : Bound φ env.length)
    (hvalid : ∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' φ s) :
    (hilbSysV V E hNE hM).ProvCtx (env.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM])
      (numV V E hNE hM (chi (env ++ [10]) (J_trans env.length φ))) := by
  let M : Nat := env.foldr max 10 + 1 - 11
  have henv_le : ∀ x, x ∈ env → x ≤ env.foldr max 10 := mem_le_foldr_max env 10
  have henv_lt : ∀ x, x ∈ env → 11 ≤ x ∧ x < 11 + M := fun x hx =>
    ⟨henv x hx, by have := henv_le x hx; omega⟩
  let r : Nat → Nat := fun i => if i < env.length then 11 + M - 1 - env.getD i 11 else M
  have hget : ∀ i, i < (env ++ [10]).length → (envDown (M + 1)).getD (r i) 0 = (env ++ [10]).getD i 0 := by
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < env.length
    · have hmem : env.getD i 11 ∈ env := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      have ⟨hge, hltM⟩ := henv_lt _ hmem
      have hget_app : (env ++ [10]).getD i 0 = env.getD i 11 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      rw [hget_app]; simp only [r, if_pos hlt]
      rw [envDown_getD (M + 1) (11 + M - 1 - env.getD i 11) (by omega)]
      omega
    · have heq : i = env.length := by omega
      subst heq
      simp only [r, if_neg (Nat.lt_irrefl _)]
      rw [envDown_getD (M + 1) M (by omega)]
      simp [List.getD_eq_getElem?_getD]
  have hr : ∀ i, i < (env ++ [10]).length → r i < (envDown (M + 1)).length := by
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [envDown_length]
    by_cases hlt : i < env.length
    · have hmem : env.getD i 11 ∈ env := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      have ⟨hge, hltM⟩ := henv_lt _ hmem
      simp only [r, if_pos hlt]; omega
    · simp only [r, if_neg hlt]; omega
  have hren_J : rename r (J_trans env.length φ) = J_trans M (rename r φ) := by
    rw [rename_J_trans]; simp [r]
  have hchi_eq : chi (envDown (M + 1)) (J_trans M (rename r φ)) = chi (env ++ [10]) (J_trans env.length φ) := by
    rw [← hren_J]
    exact chi_rename_eq (J_trans env.length φ) (env ++ [10]) (envDown (M + 1)) r
      (by rw [List.length_append, List.length_singleton]; exact bound_J_trans φ env.length (env.length + 1) (bound_mono φ hφ (Nat.le_succ _)) (Nat.lt_succ_self _))
      hget hr
  have hφ'_bound : Bound (rename r φ) M :=
    bound_rename φ env.length M r hφ (fun i hi => by
      have hmem : env.getD i 11 ∈ env := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
      have ⟨hge, hltM⟩ := henv_lt _ hmem
      simp only [r, if_pos hi]; omega)
  let eqAll := eqOn (List.range M)
  have heqAll_bound : Bound eqAll M := bound_eqOn _ M (fun i hi => List.mem_range.mp hi)
  have himp_raw := zf_allPrefix_to_V V E hNE hM M (.imp eqAll (rename r φ))
    ⟨heqAll_bound, hφ'_bound⟩
    (fun i hi => by
      simp only [J_trans, freeIn, Bool.or_eq_true]
      exact Or.inl (freeIn_J_trans_eqOn M (List.range M) i (List.mem_range.mpr hi)))
    (fun V' E' hNE' hM' s _ => (eval_rename E' φ r s).mpr (hvalid V' E' hNE' hM' _))
  have heq_raw := zf_allPrefix_to_V V E hNE hM M eqAll heqAll_bound
    (fun i hi => freeIn_J_trans_eqOn M (List.range M) i (List.mem_range.mpr hi))
    (fun V' E' _ _ s => eval_eqOn E' _ s)
  simp only [J_trans, chi] at himp_raw
  rw [← icV_num V E hNE hM] at himp_raw
  have hfull := (hilbSysV V E hNE hM).ctx_impE himp_raw heq_raw
  rw [hchi_eq] at hfull
  let allLbls : List Nat := (List.range M).reverse.map (fun t => 11 + t)
  let drop : List Nat := allLbls.filter (fun w => !env.contains w)
  have hfull' : (hilbSysV V E hNE hM).ProvCtx ((drop.map (D_lblV V E hNE hM) ++ env.map (D_lblV V E hNE hM)) ++ [C_emptyV V E hNE hM])
      (numV V E hNE hM (chi (env ++ [10]) (J_trans env.length φ))) := by
    refine (hilbSysV V E hNE hM).ctx_wk (fun x hx => ?_) hfull
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · rw [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      rw [List.mem_append]; apply Or.inl; rw [List.mem_append]
      by_cases hmem : 11 + t ∈ env
      · exact Or.inr (List.mem_map.mpr ⟨11 + t, hmem, rfl⟩)
      · apply Or.inl
        refine List.mem_map.mpr ⟨11 + t, ?_, rfl⟩
        simp only [drop, allLbls, List.mem_filter, List.mem_map, Bool.not_eq_true']
        refine ⟨⟨t, ht, rfl⟩, ?_⟩
        cases hc : env.contains (11 + t) with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hmem
    · exact List.mem_append_right _ hx
  have hnd_all : allLbls.Nodup :=
    nodup_map_inj (fun a b h => by omega) (nodup_reverse_local List.nodup_range)
  refine elim_unused_D V E hNE hM env drop _ henv
    (fun x hx => by
      simp only [drop, allLbls, List.mem_filter, List.mem_map] at hx
      obtain ⟨⟨t, _, rfl⟩, _⟩ := hx; omega)
    (nodup_filter_local _ hnd_all)
    (fun x hx hmem => by
      simp only [drop, List.mem_filter, Bool.not_eq_true'] at hx
      have hc := List.contains_iff_mem.mpr hmem
      rw [hx.2] at hc; cases hc)
    (fun x hx => by
      simp only [drop, allLbls, List.mem_filter, List.mem_map, Bool.not_eq_true'] at hx
      obtain ⟨⟨t, _, rfl⟩, hnot⟩ := hx
      exact vac_to_vacUnder V E hNE hM (vac_chi V E hNE hM (env ++ [10])
        (fun y hy => by
          rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact Nat.le_trans (by omega) (henv y hy)
          · omega)
        (J_trans env.length φ)
        (by rw [List.length_append, List.length_singleton]; exact bound_J_trans φ env.length (env.length + 1) (bound_mono φ hφ (Nat.le_succ _)) (Nat.lt_succ_self _))
        (11 + t) (by omega)
        (fun h => by
          rw [List.mem_append, List.mem_singleton] at h
          rcases h with h | h
          · have hc := List.contains_iff_mem.mpr h; rw [hnot] at hc; cases hc
          · omega)))
    hfull'

end Sigma1Ctx

/-! ### Part 3B: `eval`/`Bound` Specs, `fProvCtx`, `NumCodePair`, and `N11`/`N12` Simultaneous Induction -/

private theorem eval_fEmpty {V : Type} (E : V → V → Prop) (a : Nat) (s : Nat → V) :
    eval E (fEmpty a) s ↔ Empty E (s a) := Iff.rfl

private theorem eval_fSucc {V : Type} (E : V → V → Prop) (a b : Nat) (s : Nat → V) :
    eval E (fSucc a b) s ↔ Succ E (s a) (s b) := by
  simp only [fSucc, fIff, eval, pushValue, Succ, iff_iff_implies_and_implies]

private theorem eval_fPair {V : Type} (E : V → V → Prop) (a b p : Nat) (s : Nat → V) :
    eval E (fPair a b p) s ↔ Pair E (s a) (s b) (s p) := by
  simp only [fPair, fIff, eval, pushValue, Pair, iff_iff_implies_and_implies]

private theorem eval_fOrderedPair {V : Type} (E : V → V → Prop) (a b p : Nat) (s : Nat → V) :
    eval E (fOrderedPair a b p) s ↔ OrderedPair E (s a) (s b) (s p) := by
  simp only [fOrderedPair, eval, eval_fPair, pushValue, OrderedPair]

private theorem eval_fAt {V : Type} (E : V → V → Prop) (f x y : Nat) (s : Nat → V) :
    eval E (fAt f x y) s ↔ At E (s f) (s x) (s y) := by
  simp only [fAt, eval, eval_fOrderedPair, pushValue, At]

private theorem eval_fFunctionOn {V : Type} (E : V → V → Prop) (f d : Nat) (s : Nat → V) :
    eval E (fFunctionOn f d) s ↔ FunctionOn E (s f) (s d) := by
  simp only [fFunctionOn, eval, eval_fAt, eval_fOrderedPair, pushValue, FunctionOn]

private theorem eval_fInductive {V : Type} (E : V → V → Prop) (a : Nat) (s : Nat → V) :
    eval E (fInductive a) s ↔ Inductive E (s a) := by
  simp only [fInductive, eval, eval_fEmpty, eval_fSucc, pushValue, Inductive]

private theorem eval_fOmega {V : Type} (E : V → V → Prop) (w : Nat) (s : Nat → V) :
    eval E (fOmega w) s ↔ Omega E (s w) := by
  simp only [fOmega, eval, eval_fInductive, pushValue, Omega]

private theorem eval_fNatObject {V : Type} (E : V → V → Prop) (x : Nat) (s : Nat → V) :
    eval E (fNatObject x) s ↔ NatObject E (s x) := by
  simp only [fNatObject, eval, eval_fOmega, pushValue, NatObject]

private theorem eval_fNum {V : Type} (E : V → V → Prop) : ∀ (k a : Nat) (s : Nat → V),
    eval E (fNum k a) s ↔ Numeral E k (s a)
  | 0, a, s => eval_fEmpty E a s
  | k + 1, a, s => by
    simp only [fNum, eval, eval_fNum E k 0, eval_fSucc, pushValue, Numeral]

private theorem eval_fAdd {V : Type} (E : V → V → Prop) (a b c : Nat) (s : Nat → V) :
    eval E (fAdd a b c) s ↔ PalomarZF207History.Add E (s a) (s b) (s c) := by
  simp only [fAdd, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue, PalomarZF207History.Add]

private theorem eval_fMul {V : Type} (E : V → V → Prop) (a b c : Nat) (s : Nat → V) :
    eval E (fMul a b c) s ↔ PalomarZF207History.Mul E (s a) (s b) (s c) := by
  simp only [fMul, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, eval_fAdd, pushValue, PalomarZF207History.Mul]

private theorem eval_fCantor {V : Type} (E : V → V → Prop) (a b z : Nat) (s : Nat → V) :
    eval E (fCantor a b z) s ↔ Cantor E (s a) (s b) (s z) := by
  simp only [fCantor, eval, eval_fNatObject, eval_fNum, eval_fAdd, eval_fSucc, eval_fMul, pushValue, Cantor]
  constructor
  · rintro ⟨h1, h2, h3, two, sum, next, prod, tb, tz, htwo, hadd, hsucc, hmul1, hmul2, hmul3, hadd2⟩
    exact ⟨h1, h2, h3, two, sum, next, prod, tb, tz, tz, htwo, hadd, hsucc, hmul1, hmul2, hmul3, hadd2, rfl⟩
  · rintro ⟨h1, h2, h3, two, sum, next, prod, tb, tz, tot, htwo, hadd, hsucc, hmul1, hmul2, hmul3, hadd2, rfl⟩
    exact ⟨h1, h2, h3, two, sum, next, prod, tb, tz, htwo, hadd, hsucc, hmul1, hmul2, hmul3, hadd2⟩

private theorem eval_fCalcIc {V : Type} (E : V → V → Prop) (a b r : Nat) (s : Nat → V) :
    eval E (fCalcIc a b r) s ↔ CalcIc E (s a) (s b) (s r) := by
  simp only [fCalcIc, eval, eval_fCantor, eval_fNum, eval_fMul, pushValue, CalcIc]

private theorem eval_fCalcMc {V : Type} (E : V → V → Prop) (a b r : Nat) (s : Nat → V) :
    eval E (fCalcMc a b r) s ↔ CalcMc E (s a) (s b) (s r) := by
  simp only [fCalcMc, eval, eval_fCalcIc, eval_fSucc, pushValue, CalcMc]

private theorem eval_fCalcUc {V : Type} (E : V → V → Prop) (a b r : Nat) (s : Nat → V) :
    eval E (fCalcUc a b r) s ↔ CalcUc E (s a) (s b) (s r) := by
  simp only [fCalcUc, eval, eval_fCantor, eval_fNum, eval_fMul, eval_fAdd, pushValue, CalcUc]

private theorem eval_fCalcEc {V : Type} (E : V → V → Prop) (a b r : Nat) (s : Nat → V) :
    eval E (fCalcEc a b r) s ↔ CalcEc E (s a) (s b) (s r) := by
  simp only [fCalcEc, eval, eval_fCantor, eval_fNum, eval_fMul, eval_fAdd, pushValue, CalcEc]

private theorem eval_fCalcNc {V : Type} (E : V → V → Prop) (a r : Nat) (s : Nat → V) :
    eval E (fCalcNc a r) s ↔ CalcNc E (s a) (s r) := by
  simp only [fCalcNc, eval, eval_fNum, eval_fCalcIc, pushValue, CalcNc]

private theorem bound_fEmpty (a n : Nat) (ha : a < n) : Bound (fEmpty a) n := by
  simp [fEmpty, fNot, Bound]; omega

private theorem bound_fSucc (a b n : Nat) (ha : a < n) (hb : b < n) : Bound (fSucc a b) n := by
  simp [fSucc, fIff, Bound]; omega

private theorem bound_fAt (f x y n : Nat) (hf : f < n) (hx : x < n) (hy : y < n) : Bound (fAt f x y) n := by
  simp [fAt, fOrderedPair, fPair, fIff, Bound]; omega

private theorem bound_fFunctionOn (f d n : Nat) (hf : f < n) (hd : d < n) : Bound (fFunctionOn f d) n := by
  simp [fFunctionOn, fAt, fOrderedPair, fPair, fIff, Bound]; omega

private theorem bound_fNatObject (x n : Nat) (hx : x < n) : Bound (fNatObject x) n := by
  simp [fNatObject, fOmega, fInductive, fEmpty, fSucc, fIff, fNot, Bound]; omega

private theorem bound_fAdd (a b c n : Nat) (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fAdd a b c) n := by
  refine ⟨bound_fNatObject _ _ ha, bound_fNatObject _ _ hb, bound_fNatObject _ _ hc,
    bound_fEmpty _ _ (by omega), bound_fSucc _ _ _ (by omega) (by omega),
    bound_fFunctionOn _ _ _ (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
    bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
    ⟨⟨by omega, by omega⟩, bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fNatObject _ _ (by omega)⟩,
    ⟨⟨by omega, by omega⟩, bound_fSucc _ _ _ (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
     bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fSucc _ _ _ (by omega) (by omega)⟩⟩

private theorem bound_fMul (a b c n : Nat) (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fMul a b c) n := by
  refine ⟨bound_fNatObject _ _ ha, bound_fNatObject _ _ hb, bound_fNatObject _ _ hc,
    bound_fEmpty _ _ (by omega), bound_fSucc _ _ _ (by omega) (by omega),
    bound_fFunctionOn _ _ _ (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
    bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
    ⟨⟨by omega, by omega⟩, bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fNatObject _ _ (by omega)⟩,
    ⟨⟨by omega, by omega⟩, bound_fSucc _ _ _ (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
     bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fAdd _ _ _ _ (by omega) (by omega) (by omega)⟩⟩

private theorem bound_fBeta (c d i x n : Nat) (hc : c < n) (hd : d < n) (hi : i < n) (hx : x < n) : Bound (fBeta c d i x) n := by
  refine ⟨bound_fNatObject _ _ hc, bound_fNatObject _ _ hd, bound_fNatObject _ _ hi, bound_fNatObject _ _ hx,
    bound_fSucc _ _ _ (by omega) (by omega), bound_fMul _ _ _ _ (by omega) (by omega) (by omega),
    bound_fSucc _ _ _ (by omega) (by omega), bound_fMul _ _ _ _ (by omega) (by omega) (by omega),
    bound_fAdd _ _ _ _ (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩

private theorem bound_fCantor (a b z n : Nat) (ha : a < n) (hb : b < n) (hz : z < n) : Bound (fCantor a b z) n := by
  refine ⟨bound_fNatObject _ _ ha, bound_fNatObject _ _ hb, bound_fNatObject _ _ hz,
    bound_fNum_local 2 5 _ (by omega), bound_fAdd _ _ _ _ (by omega) (by omega) (by omega),
    bound_fSucc _ _ _ (by omega) (by omega), bound_fMul _ _ _ _ (by omega) (by omega) (by omega),
    bound_fMul _ _ _ _ (by omega) (by omega) (by omega), bound_fMul _ _ _ _ (by omega) (by omega) (by omega),
    bound_fAdd _ _ _ _ (by omega) (by omega) (by omega)⟩

private theorem bound_fCalcIc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcIc a b r) n :=
  ⟨bound_fCantor _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 4 0 _ (by omega),
   bound_fMul _ _ _ _ (by omega) (by omega) (by omega)⟩

private theorem bound_fCalcMc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcMc a b r) n :=
  ⟨bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fSucc _ _ _ (by omega) (by omega)⟩

private theorem bound_fCalcUc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcUc a b r) n :=
  ⟨bound_fCantor _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 4 2 _ (by omega),
   bound_fMul _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 2 0 _ (by omega),
   bound_fAdd _ _ _ _ (by omega) (by omega) (by omega)⟩

private theorem bound_fCalcEc (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcEc a b r) n :=
  ⟨bound_fCantor _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 4 2 _ (by omega),
   bound_fMul _ _ _ _ (by omega) (by omega) (by omega), bound_fNum_local 3 0 _ (by omega),
   bound_fAdd _ _ _ _ (by omega) (by omega) (by omega)⟩

private theorem bound_fCalcNc (a r n : Nat) (ha : a < n) (hr : r < n) : Bound (fCalcNc a r) n :=
  ⟨bound_fNum_local 1 0 _ (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩

private theorem bound_fCalcGateG (a b c r n : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (hr : r < n) :
    Bound (fCalcGateG a b c r) n := by
  refine ⟨bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcNc _ _ _ (by omega) (by omega),
    bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcNc _ _ _ (by omega) (by omega),
    bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcNc _ _ _ (by omega) (by omega),
    bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcNc _ _ _ (by omega) (by omega),
    bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
    bound_fCalcNc _ _ _ (by omega) (by omega),
    bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩

private theorem bound_fCalcAxiom (x n : Nat) (hx : x < n) : Bound (fCalcAxiom x) n := by
  refine ⟨bound_fEmpty _ _ hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega),
      bound_fNatObject _ _ (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega),
      bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega),
      bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega),
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega),
      bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega),
      bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcEc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega),
      bound_fCalcEc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega),
      bound_fCalcEc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega),
      bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega),
      bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩
  · exact ⟨bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega),
      ⟨⟨by omega, by omega⟩, trivial⟩, ⟨⟨by omega, by omega⟩, trivial⟩,
      bound_fCalcEc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcMc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcGateG _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcNc _ _ _ (by omega) (by omega)⟩

private theorem bound_fArithProvC1Var : Bound fArithProvC1Var 1 := by
  refine ⟨bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega),
    bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega),
    bound_fSucc _ _ _ (by omega) (by omega), bound_fBeta _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    ⟨⟨by omega, by omega⟩, bound_fNatObject _ _ (by omega),
     bound_fBeta _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
     bound_fCalcAxiom _ _ (by omega),
     ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, bound_fBeta _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      bound_fBeta _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega)⟩,
     ⟨⟨by omega, by omega⟩, bound_fNatObject _ _ (by omega),
      bound_fBeta _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
      bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega)⟩⟩⟩

private def fProv (a : Nat) : Formula := rename (fun _ => a) fArithProvC1Var

private theorem bound_fProv (a n : Nat) (ha : a < n) : Bound (fProv a) n :=
  bound_rename fArithProvC1Var 1 n (fun _ => a) bound_fArithProvC1Var (fun _ _ => ha)

private def fCalcAndC (a b r : Nat) : Formula :=
  .ex (.ex (.and (fCalcNc (b + 2) 1) (.and (fCalcIc (a + 2) 1 0) (fCalcNc 0 (r + 2)))))

private def fCalcIffC (a b r : Nat) : Formula :=
  .ex (.ex (.and (fCalcIc (a + 2) (b + 2) 1) (.and (fCalcIc (b + 2) (a + 2) 0) (fCalcAndC 1 0 (r + 2)))))

private def fCalcExC (v b r : Nat) : Formula :=
  .ex (.ex (.and (fCalcNc (b + 2) 1) (.and (fCalcUc (v + 2) 1 0) (fCalcNc 0 (r + 2)))))

private def fStepN (v d s prev r : Nat) : Formula :=
  .ex (.ex (.and (fCalcAndC (prev + 2) (s + 2) 1) (.and (fCalcAndC (d + 2) 1 0) (fCalcExC (v + 2) 0 (r + 2)))))

private def fFoldIcAux (d : Nat) : List Nat → Nat → Nat → Formula
  | [], a, r => .eq (a + d) r
  | g :: gs, a, r => .ex (.and (fFoldIcAux (d + 1) gs a 0) (fCalcIc (g + d + 1) 0 (r + 1)))

private def fProvCtx (Γ : List Nat) (a : Nat) : Formula :=
  .ex (.and (fFoldIcAux 1 Γ a 0) (fProv 0))

private def fVacUnder (e0 v a : Nat) : Formula :=
  .ex (.ex (.and (fCalcUc (v + 2) (a + 2) 1) (.and (fCalcIc (a + 2) 1 0) (fProvCtx [e0 + 2] 0))))

private theorem bound_fCalcAndC (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcAndC a b r) n :=
  ⟨bound_fCalcNc _ _ _ (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcNc _ _ _ (by omega) (by omega)⟩

private theorem bound_fCalcIffC (a b r n : Nat) (ha : a < n) (hb : b < n) (hr : r < n) : Bound (fCalcIffC a b r) n :=
  ⟨bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcAndC _ _ _ _ (by omega) (by omega) (by omega)⟩

private theorem bound_fCalcExC (v b r n : Nat) (hv : v < n) (hb : b < n) (hr : r < n) : Bound (fCalcExC v b r) n :=
  ⟨bound_fCalcNc _ _ _ (by omega) (by omega), bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcNc _ _ _ (by omega) (by omega)⟩

private theorem bound_fStepN (v d s prev r n : Nat) (hv : v < n) (hd : d < n) (hs : s < n) (hp : prev < n) (hr : r < n) :
    Bound (fStepN v d s prev r) n :=
  ⟨bound_fCalcAndC _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcAndC _ _ _ _ (by omega) (by omega) (by omega),
   bound_fCalcExC _ _ _ _ (by omega) (by omega) (by omega)⟩

private theorem bound_fFoldIcAux : ∀ (Γ : List Nat) (d a r n : Nat),
    (∀ g, g ∈ Γ → g + d < n) → a + d < n → r < n → Bound (fFoldIcAux d Γ a r) n
  | [], _, _, _, _, _, ha, hr => ⟨ha, hr⟩
  | g :: gs, d, a, r, n, hΓ, ha, hr =>
    ⟨bound_fFoldIcAux gs (d + 1) a 0 (n + 1)
      (fun x hx => by have := hΓ x (List.mem_cons_of_mem _ hx); omega)
      (by omega) (Nat.zero_lt_succ _),
     bound_fCalcIc _ _ _ _ (by have := hΓ g List.mem_cons_self; omega) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hr)⟩

private theorem bound_fProvCtx (Γ : List Nat) (a n : Nat) (hΓ : ∀ g, g ∈ Γ → g < n) (ha : a < n) :
    Bound (fProvCtx Γ a) n :=
  ⟨bound_fFoldIcAux Γ 1 a 0 (n + 1)
    (fun x hx => by have := hΓ x hx; omega) (by omega) (Nat.zero_lt_succ _),
   bound_fProv 0 (n + 1) (Nat.zero_lt_succ _)⟩

private theorem bound_fVacUnder (e0 v a n : Nat) (he0 : e0 < n) (hv : v < n) (ha : a < n) :
    Bound (fVacUnder e0 v a) n :=
  ⟨bound_fCalcUc _ _ _ _ (by omega) (by omega) (by omega), bound_fCalcIc _ _ _ _ (by omega) (by omega) (by omega),
   bound_fProvCtx [e0 + 2] 0 (n + 2) (fun g hg => by cases hg with | head => omega | tail _ h => cases h) (by omega)⟩

/-! #### `NumCodePair` Formula (parameters: `n11_0, n12_0, v11, v12, d11, d12, s12_11, s11_12`) -/

private def fNumCodePair (k r11 r12 n11_0 n12_0 v11 v12 d11 d12 s12_11 s11_12 : Nat) : Formula :=
  .and (fNatObject r11) (.and (fNatObject r12)
  (.ex (.ex (.ex (.ex -- k'=3, f1=2, f2=1, z=0; all outer +4
    (.and (fEmpty 0)
    (.and (fSucc (k + 4) 3)
    (.and (fFunctionOn 2 3)
    (.and (fFunctionOn 1 3)
    (.and (fAt 2 0 (n11_0 + 4))
    (.and (fAt 1 0 (n12_0 + 4))
    (.and (fAt 2 (k + 4) (r11 + 4))
    (.and (fAt 1 (k + 4) (r12 + 4))
    (.and (.all (.imp (.mem 0 4) (.all (.all (.imp (fAt 5 2 1) (.imp (fAt 4 2 0) (.and (fNatObject 1) (fNatObject 0))))))))
      (.all (.imp (.mem 0 (k + 5)) -- i=0; f1=3, f2=2
        (.ex (.ex (.ex (.ex (.ex -- i'=4, a11=3, a12=2, b11=1, b12=0; i=5, f2=7, f1=8, outer +10
          (.and (fSucc 5 4)
          (.and (fAt 8 5 3)
          (.and (fAt 7 5 2)
          (.and (fAt 8 4 1)
          (.and (fAt 7 4 0)
          (.and (fStepN (v12 + 10) (d12 + 10) (s12_11 + 10) 2 1)
            (fStepN (v11 + 10) (d11 + 10) (s11_12 + 10) 3 0))))))))))))))))))))))))))))

private theorem bound_fNumCodePair (k r11 r12 n11_0 n12_0 v11 v12 d11 d12 s12_11 s11_12 n : Nat)
    (hk : k < n) (hr11 : r11 < n) (hr12 : r12 < n) (hn11 : n11_0 < n) (hn12 : n12_0 < n)
    (hv11 : v11 < n) (hv12 : v12 < n) (hd11 : d11 < n) (hd12 : d12 < n) (hs1 : s12_11 < n) (hs2 : s11_12 < n) :
    Bound (fNumCodePair k r11 r12 n11_0 n12_0 v11 v12 d11 d12 s12_11 s11_12) n := by
  refine ⟨bound_fNatObject _ _ hr11, bound_fNatObject _ _ hr12,
    bound_fEmpty _ _ (by omega), bound_fSucc _ _ _ (by omega) (by omega),
    bound_fFunctionOn _ _ _ (by omega) (by omega), bound_fFunctionOn _ _ _ (by omega) (by omega),
    bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
    bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
    ⟨⟨by omega, by omega⟩, bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
     bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fNatObject _ _ (by omega), bound_fNatObject _ _ (by omega)⟩,
    ⟨⟨by omega, by omega⟩, bound_fSucc _ _ _ (by omega) (by omega),
     bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
     bound_fAt _ _ _ _ (by omega) (by omega) (by omega), bound_fAt _ _ _ _ (by omega) (by omega) (by omega),
     bound_fStepN _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
     bound_fStepN _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩⟩

private theorem eval_congr_bound {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (n : Nat) (s1 s2 : Nat → V),
      Bound f n → (∀ i, i < n → s1 i = s2 i) → (eval E f s1 ↔ eval E f s2)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp [eval, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp [eval, h i hi, h j hj]
  | .and a b, n, s1, s2, ⟨ha, hb⟩, h => and_congr (eval_congr_bound E a n s1 s2 ha h) (eval_congr_bound E b n s1 s2 hb h)
  | .or a b, n, s1, s2, ⟨ha, hb⟩, h => or_congr (eval_congr_bound E a n s1 s2 ha h) (eval_congr_bound E b n s1 s2 hb h)
  | .imp a b, n, s1, s2, ⟨ha, hb⟩, h => imp_congr (eval_congr_bound E a n s1 s2 ha h) (eval_congr_bound E b n s1 s2 hb h)
  | .all a, n, s1, s2, ha, h => forall_congr' fun x =>
      eval_congr_bound E a (n + 1) (pushValue s1 x) (pushValue s2 x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))
  | .ex a, n, s1, s2, ha, h => exists_congr fun x =>
      eval_congr_bound E a (n + 1) (pushValue s1 x) (pushValue s2 x) ha (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))

section Sigma1Part3B

variable (V : Type) (E : V → V → Prop) (hNE : Nonempty V) (hM : Model E)
include hNE hM

private theorem eval_fProv (a : Nat) (s : Nat → V) :
    eval E (fProv a) s ↔ InternalProvC E (s a) := by
  rw [fProv, eval_rename, fArithProvC1Var_iff V E hNE hM]

private theorem eval_fCalcAndC (a b r : Nat) (s : Nat → V)
    (ha : NatObject E (s a)) (hb : NatObject E (s b)) :
    eval E (fCalcAndC a b r) s ↔ s r = ((hilbSysV V E hNE hM).andC ⟨s a, ha⟩ ⟨s b, hb⟩).val := by
  simp only [fCalcAndC, eval, eval_fCalcNc, eval_fCalcIc, pushValue]
  constructor
  · rintro ⟨w1, w0, hw1, hw0, hres⟩
    have h1 : w1 = ((hilbSysV V E hNE hM).nc ⟨s b, hb⟩).val := by
      obtain ⟨o1, ho1, hi1⟩ := hw1
      have := numeral_uniq V E hNE hM 1 ho1 (numV_spec V E hNE hM 1)
      subst this
      exact calcIc_uniq V E hNE hM hi1 (icV_spec V E hNE hM ⟨s b, hb⟩ (numV V E hNE hM 1))
    subst h1
    have h0 : w0 = ((hilbSysV V E hNE hM).ic ⟨s a, ha⟩ ((hilbSysV V E hNE hM).nc ⟨s b, hb⟩)).val :=
      calcIc_uniq V E hNE hM hw0 (icV_spec V E hNE hM ⟨s a, ha⟩ _)
    subst h0
    obtain ⟨o2, ho2, hi2⟩ := hres
    have := numeral_uniq V E hNE hM 1 ho2 (numV_spec V E hNE hM 1)
    subst this
    exact calcIc_uniq V E hNE hM hi2 (icV_spec V E hNE hM _ (numV V E hNE hM 1))
  · intro heq
    refine ⟨((hilbSysV V E hNE hM).nc ⟨s b, hb⟩).val,
      ((hilbSysV V E hNE hM).ic ⟨s a, ha⟩ ((hilbSysV V E hNE hM).nc ⟨s b, hb⟩)).val,
      ncV_spec V E hNE hM ⟨s b, hb⟩,
      icV_spec V E hNE hM ⟨s a, ha⟩ _, ?_⟩
    rw [heq]; exact ncV_spec V E hNE hM _

private theorem eval_fCalcIffC (a b r : Nat) (s : Nat → V)
    (ha : NatObject E (s a)) (hb : NatObject E (s b)) :
    eval E (fCalcIffC a b r) s ↔ s r = ((hilbSysV V E hNE hM).iffC ⟨s a, ha⟩ ⟨s b, hb⟩).val := by
  simp only [fCalcIffC, eval, eval_fCalcIc, pushValue]
  constructor
  · rintro ⟨w1, w0, hw1, hw0, hand⟩
    have h1 : w1 = ((hilbSysV V E hNE hM).ic ⟨s a, ha⟩ ⟨s b, hb⟩).val :=
      calcIc_uniq V E hNE hM hw1 (icV_spec V E hNE hM ⟨s a, ha⟩ ⟨s b, hb⟩)
    have h0 : w0 = ((hilbSysV V E hNE hM).ic ⟨s b, hb⟩ ⟨s a, ha⟩).val :=
      calcIc_uniq V E hNE hM hw0 (icV_spec V E hNE hM ⟨s b, hb⟩ ⟨s a, ha⟩)
    subst h1; subst h0
    have := (eval_fCalcAndC V E hNE hM 1 0 (r + 2) (pushValue (pushValue s _) _)
      ((hilbSysV V E hNE hM).ic ⟨s a, ha⟩ ⟨s b, hb⟩).2
      ((hilbSysV V E hNE hM).ic ⟨s b, hb⟩ ⟨s a, ha⟩).2).mp hand
    exact this
  · intro heq
    refine ⟨((hilbSysV V E hNE hM).ic ⟨s a, ha⟩ ⟨s b, hb⟩).val,
      ((hilbSysV V E hNE hM).ic ⟨s b, hb⟩ ⟨s a, ha⟩).val,
      icV_spec V E hNE hM ⟨s a, ha⟩ ⟨s b, hb⟩,
      icV_spec V E hNE hM ⟨s b, hb⟩ ⟨s a, ha⟩, ?_⟩
    exact (eval_fCalcAndC V E hNE hM 1 0 (r + 2) (pushValue (pushValue s _) _)
      ((hilbSysV V E hNE hM).ic ⟨s a, ha⟩ ⟨s b, hb⟩).2
      ((hilbSysV V E hNE hM).ic ⟨s b, hb⟩ ⟨s a, ha⟩).2).mpr heq

private theorem eval_fCalcExC (v b r : Nat) (s : Nat → V)
    (hv : NatObject E (s v)) (hb : NatObject E (s b)) :
    eval E (fCalcExC v b r) s ↔ s r = ((hilbSysV V E hNE hM).exC ⟨s v, hv⟩ ⟨s b, hb⟩).val := by
  simp only [fCalcExC, eval, eval_fCalcNc, eval_fCalcUc, pushValue]
  constructor
  · rintro ⟨w1, w0, hw1, hw0, hres⟩
    have h1 : w1 = ((hilbSysV V E hNE hM).nc ⟨s b, hb⟩).val := by
      obtain ⟨o1, ho1, hi1⟩ := hw1
      have := numeral_uniq V E hNE hM 1 ho1 (numV_spec V E hNE hM 1)
      subst this
      exact calcIc_uniq V E hNE hM hi1 (icV_spec V E hNE hM ⟨s b, hb⟩ (numV V E hNE hM 1))
    subst h1
    have h0 : w0 = ((hilbSysV V E hNE hM).uc ⟨s v, hv⟩ ((hilbSysV V E hNE hM).nc ⟨s b, hb⟩)).val :=
      calcUc_uniq V E hNE hM hw0 (ucV_spec V E hNE hM ⟨s v, hv⟩ _)
    subst h0
    obtain ⟨o2, ho2, hi2⟩ := hres
    have := numeral_uniq V E hNE hM 1 ho2 (numV_spec V E hNE hM 1)
    subst this
    exact calcIc_uniq V E hNE hM hi2 (icV_spec V E hNE hM _ (numV V E hNE hM 1))
  · intro heq
    refine ⟨((hilbSysV V E hNE hM).nc ⟨s b, hb⟩).val,
      ((hilbSysV V E hNE hM).uc ⟨s v, hv⟩ ((hilbSysV V E hNE hM).nc ⟨s b, hb⟩)).val,
      ncV_spec V E hNE hM ⟨s b, hb⟩,
      ucV_spec V E hNE hM ⟨s v, hv⟩ _, ?_⟩
    rw [heq]; exact ncV_spec V E hNE hM _

private noncomputable def stepNV (v d s prev : NatV V E) : NatV V E :=
  (hilbSysV V E hNE hM).exC v ((hilbSysV V E hNE hM).andC d ((hilbSysV V E hNE hM).andC prev s))

private theorem eval_fStepN (v d sf prev r : Nat) (s : Nat → V)
    (hv : NatObject E (s v)) (hd : NatObject E (s d)) (hs : NatObject E (s sf)) (hp : NatObject E (s prev)) :
    eval E (fStepN v d sf prev r) s ↔
      s r = (stepNV V E hNE hM ⟨s v, hv⟩ ⟨s d, hd⟩ ⟨s sf, hs⟩ ⟨s prev, hp⟩).val := by
  simp only [fStepN, eval]
  constructor
  · rintro ⟨w1, w0, h1, h0, h2⟩
    have hw1 : w1 = ((hilbSysV V E hNE hM).andC ⟨s prev, hp⟩ ⟨s sf, hs⟩).val :=
      (eval_fCalcAndC V E hNE hM (prev + 2) (sf + 2) 1 (pushValue (pushValue s w1) w0) hp hs).mp h1
    subst hw1
    have hw0 : w0 = ((hilbSysV V E hNE hM).andC ⟨s d, hd⟩ ((hilbSysV V E hNE hM).andC ⟨s prev, hp⟩ ⟨s sf, hs⟩)).val :=
      (eval_fCalcAndC V E hNE hM (d + 2) 1 0 (pushValue (pushValue s _) w0) hd _).mp h0
    subst hw0
    exact (eval_fCalcExC V E hNE hM (v + 2) 0 (r + 2) (pushValue (pushValue s _) _) hv _).mp h2
  · intro heq
    refine ⟨((hilbSysV V E hNE hM).andC ⟨s prev, hp⟩ ⟨s sf, hs⟩).val,
      ((hilbSysV V E hNE hM).andC ⟨s d, hd⟩ ((hilbSysV V E hNE hM).andC ⟨s prev, hp⟩ ⟨s sf, hs⟩)).val, ?_, ?_, ?_⟩
    · exact (eval_fCalcAndC V E hNE hM (prev + 2) (sf + 2) 1 _ hp hs).mpr rfl
    · exact (eval_fCalcAndC V E hNE hM (d + 2) 1 0 _ hd _).mpr rfl
    · exact (eval_fCalcExC V E hNE hM (v + 2) 0 (r + 2) _ hv _).mpr heq

private theorem eval_fFoldIcAux : ∀ (Γ : List Nat) (ΓV : List (NatV V E)) (d a r : Nat) (s : Nat → V)
    (aV : NatV V E),
    Γ.map (fun g => s (g + d)) = ΓV.map Subtype.val → s (a + d) = aV.val →
    (eval E (fFoldIcAux d Γ a r) s ↔ s r = (ΓV.foldr (hilbSysV V E hNE hM).ic aV).val)
  | [], [], d, a, r, s, aV, _, ha => by
    simp only [fFoldIcAux, eval, List.foldr_nil, ha]; exact eq_comm
  | [], _ :: _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h, _ => by simp at h
  | g :: gs, gV :: gsV, d, a, r, s, aV, hΓ, ha => by
    simp only [List.map_cons, List.cons.injEq] at hΓ
    simp only [fFoldIcAux, eval, eval_fCalcIc, List.foldr_cons, pushValue]
    constructor
    · rintro ⟨w, hw, hic⟩
      have hw' : w = (gsV.foldr (hilbSysV V E hNE hM).ic aV).val :=
        (eval_fFoldIcAux gs gsV (d + 1) a 0 (pushValue s w) aV
          (by simpa [pushValue] using hΓ.2) (by simpa [pushValue] using ha)).mp hw
      rw [hΓ.1, hw'] at hic
      exact calcIc_uniq V E hNE hM hic (icV_spec V E hNE hM gV _)
    · intro heq
      refine ⟨(gsV.foldr (hilbSysV V E hNE hM).ic aV).val, ?_, ?_⟩
      · exact (eval_fFoldIcAux gs gsV (d + 1) a 0 (pushValue s _) aV
          (by simpa [pushValue] using hΓ.2) (by simpa [pushValue] using ha)).mpr rfl
      · rw [hΓ.1, heq]; exact icV_spec V E hNE hM gV _

private theorem eval_fProvCtx (Γ : List Nat) (ΓV : List (NatV V E)) (a : Nat) (s : Nat → V) (aV : NatV V E)
    (hΓ : Γ.map s = ΓV.map Subtype.val) (ha : s a = aV.val) :
    eval E (fProvCtx Γ a) s ↔ (hilbSysV V E hNE hM).ProvCtx ΓV aV := by
  simp only [fProvCtx, eval]
  constructor
  · rintro ⟨w, hw, hpr⟩
    have hw' := (eval_fFoldIcAux V E hNE hM Γ ΓV 1 a 0 (pushValue s w) aV
      (by simpa [pushValue] using hΓ) (by simpa [pushValue] using ha)).mp hw
    have hpr' := (eval_fProv V E hNE hM 0 (pushValue s w)).mp hpr
    simp only [pushValue] at hpr'
    change InternalProvC E _
    exact hw' ▸ hpr'
  · intro hpr
    refine ⟨(ΓV.foldr (hilbSysV V E hNE hM).ic aV).val, ?_, ?_⟩
    · exact (eval_fFoldIcAux V E hNE hM Γ ΓV 1 a 0 (pushValue s _) aV
        (by simpa [pushValue] using hΓ) (by simpa [pushValue] using ha)).mpr rfl
    · exact (eval_fProv V E hNE hM 0 (pushValue s _)).mpr hpr

private theorem eval_fVacUnder (e0 v a : Nat) (s : Nat → V) (e0V vV aV : NatV V E)
    (he0 : s e0 = e0V.val) (hv : s v = vV.val) (ha : s a = aV.val) :
    eval E (fVacUnder e0 v a) s ↔ (hilbSysV V E hNE hM).VacUnder e0V vV aV := by
  simp only [fVacUnder, eval, eval_fCalcUc, eval_fCalcIc, pushValue]
  constructor
  · rintro ⟨w1, w0, hw1, hw0, hpr⟩
    rw [hv, ha] at hw1
    have hw1' : w1 = ((hilbSysV V E hNE hM).uc vV aV).val := calcUc_uniq V E hNE hM hw1 (ucV_spec V E hNE hM vV aV)
    subst hw1'
    rw [ha] at hw0
    have hw0' : w0 = ((hilbSysV V E hNE hM).ic aV ((hilbSysV V E hNE hM).uc vV aV)).val :=
      calcIc_uniq V E hNE hM hw0 (icV_spec V E hNE hM aV _)
    subst hw0'
    exact (eval_fProvCtx V E hNE hM [e0 + 2] [e0V] 0 (pushValue (pushValue s _) _) _
      (by simp [pushValue, he0]) rfl).mp hpr
  · intro hpr
    refine ⟨((hilbSysV V E hNE hM).uc vV aV).val,
      ((hilbSysV V E hNE hM).ic aV ((hilbSysV V E hNE hM).uc vV aV)).val, ?_, ?_, ?_⟩
    · rw [hv, ha]; exact ucV_spec V E hNE hM vV aV
    · rw [ha]; exact icV_spec V E hNE hM aV _
    · exact (eval_fProvCtx V E hNE hM [e0 + 2] [e0V] 0 (pushValue (pushValue s _) _) _
        (by simp [pushValue, he0]) rfl).mpr hpr

/-! #### Internal Simultaneous Recursion `NumCodePair`, `numCode11V`, `numCode12V` -/

private noncomputable def ncParams : Nat → V
  | 0 => (numV V E hNE hM (N11 0)).val
  | 1 => (numV V E hNE hM (N12 0)).val
  | 2 => (numV V E hNE hM 11).val
  | 3 => (numV V E hNE hM 12).val
  | 4 => (D_lblV V E hNE hM 11).val
  | 5 => (D_lblV V E hNE hM 12).val
  | 6 => (S_lblV V E hNE hM 12 11).val
  | _ => (S_lblV V E hNE hM 11 12).val

private def fNC (k r11 r12 base : Nat) : Formula :=
  fNumCodePair k r11 r12 base (base + 1) (base + 2) (base + 3) (base + 4) (base + 5) (base + 6) (base + 7)

private def NumCodePair (k r11 r12 : NatV V E) : Prop :=
  eval E (fNC 2 1 0 3) (pushValue (pushValue (pushValue (ncParams V E hNE hM) k.val) r11.val) r12.val)

private theorem eval_fNC_iff (k r11 r12 base : Nat) (s : Nat → V)
    (h0 : s base = (numV V E hNE hM (N11 0)).val)
    (h1 : s (base + 1) = (numV V E hNE hM (N12 0)).val)
    (h2 : s (base + 2) = (numV V E hNE hM 11).val)
    (h3 : s (base + 3) = (numV V E hNE hM 12).val)
    (h4 : s (base + 4) = (D_lblV V E hNE hM 11).val)
    (h5 : s (base + 5) = (D_lblV V E hNE hM 12).val)
    (h6 : s (base + 6) = (S_lblV V E hNE hM 12 11).val)
    (h7 : s (base + 7) = (S_lblV V E hNE hM 11 12).val) :
    eval E (fNC k r11 r12 base) s ↔
      NatObject E (s r11) ∧ NatObject E (s r12) ∧
      ∃ k' f1 f2 z, Empty E z ∧ Succ E (s k) k' ∧ FunctionOn E f1 k' ∧ FunctionOn E f2 k' ∧
        At E f1 z (numV V E hNE hM (N11 0)).val ∧ At E f2 z (numV V E hNE hM (N12 0)).val ∧
        At E f1 (s k) (s r11) ∧ At E f2 (s k) (s r12) ∧
        (∀ i, E i k' → ∀ a1 a2, At E f1 i a1 → At E f2 i a2 → NatObject E a1 ∧ NatObject E a2) ∧
        (∀ i, E i (s k) → ∃ i' a11 a12 b11 b12, Succ E i i' ∧ At E f1 i a11 ∧ At E f2 i a12 ∧
          At E f1 i' b11 ∧ At E f2 i' b12 ∧
          (∃ ha12 : NatObject E a12, b11 = (stepNV V E hNE hM (numV V E hNE hM 12) (D_lblV V E hNE hM 12) (S_lblV V E hNE hM 12 11) ⟨a12, ha12⟩).val) ∧
          (∃ ha11 : NatObject E a11, b12 = (stepNV V E hNE hM (numV V E hNE hM 11) (D_lblV V E hNE hM 11) (S_lblV V E hNE hM 11 12) ⟨a11, ha11⟩).val)) := by
  simp only [fNC, fNumCodePair, eval, eval_fNatObject, eval_fEmpty, eval_fSucc, eval_fFunctionOn, eval_fAt, pushValue, h0, h1]
  constructor
  · rintro ⟨hr11, hr12, k', f1, f2, z, hz, hsk, hf1, hf2, ha01, ha02, hak1, hak2, hnat, hstep⟩
    refine ⟨hr11, hr12, k', f1, f2, z, hz, hsk, hf1, hf2, ha01, ha02, hak1, hak2, hnat, ?_⟩
    intro i hi
    obtain ⟨i', a11, a12, b11, b12, hsi, hf1i, hf2i, hf1i', hf2i', hst1, hst2⟩ := hstep i hi
    have hik' : E i k' := (hsk i).mpr (Or.inl hi)
    have ⟨hna11, hna12⟩ := hnat i hik' a11 a12 hf1i hf2i
    refine ⟨i', a11, a12, b11, b12, hsi, hf1i, hf2i, hf1i', hf2i', ⟨hna12, ?_⟩, ⟨hna11, ?_⟩⟩
    · have := (eval_fStepN V E hNE hM (base + 3 + 10) (base + 5 + 10) (base + 6 + 10) 2 1
        (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s k') f1) f2) z) i) i') a11) a12) b11) b12)
        (by simpa [pushValue, h3] using (numV V E hNE hM 12).2)
        (by simpa [pushValue, h5] using (D_lblV V E hNE hM 12).2)
        (by simpa [pushValue, h6] using (S_lblV V E hNE hM 12 11).2) hna12).mp hst1
      simpa [pushValue, h3, h5, h6] using this
    · have := (eval_fStepN V E hNE hM (base + 2 + 10) (base + 4 + 10) (base + 7 + 10) 3 0
        (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s k') f1) f2) z) i) i') a11) a12) b11) b12)
        (by simpa [pushValue, h2] using (numV V E hNE hM 11).2)
        (by simpa [pushValue, h4] using (D_lblV V E hNE hM 11).2)
        (by simpa [pushValue, h7] using (S_lblV V E hNE hM 11 12).2) hna11).mp hst2
      simpa [pushValue, h2, h4, h7] using this
  · rintro ⟨hr11, hr12, k', f1, f2, z, hz, hsk, hf1, hf2, ha01, ha02, hak1, hak2, hnat, hstep⟩
    refine ⟨hr11, hr12, k', f1, f2, z, hz, hsk, hf1, hf2, ha01, ha02, hak1, hak2, hnat, ?_⟩
    intro i hi
    obtain ⟨i', a11, a12, b11, b12, hsi, hf1i, hf2i, hf1i', hf2i', ⟨hna12, hb11⟩, ⟨hna11, hb12⟩⟩ := hstep i hi
    refine ⟨i', a11, a12, b11, b12, hsi, hf1i, hf2i, hf1i', hf2i', ?_, ?_⟩
    · exact (eval_fStepN V E hNE hM (base + 3 + 10) (base + 5 + 10) (base + 6 + 10) 2 1
        (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s k') f1) f2) z) i) i') a11) a12) b11) b12)
        (by simpa [pushValue, h3] using (numV V E hNE hM 12).2)
        (by simpa [pushValue, h5] using (D_lblV V E hNE hM 12).2)
        (by simpa [pushValue, h6] using (S_lblV V E hNE hM 12 11).2) hna12).mpr (by simpa [pushValue, h3, h5, h6] using hb11)
    · exact (eval_fStepN V E hNE hM (base + 2 + 10) (base + 4 + 10) (base + 7 + 10) 3 0
        (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s k') f1) f2) z) i) i') a11) a12) b11) b12)
        (by simpa [pushValue, h2] using (numV V E hNE hM 11).2)
        (by simpa [pushValue, h4] using (D_lblV V E hNE hM 11).2)
        (by simpa [pushValue, h7] using (S_lblV V E hNE hM 11 12).2) hna11).mpr (by simpa [pushValue, h2, h4, h7] using hb12)

private theorem mem_irrefl (x : V) : ¬ E x x := by
  intro hxx
  obtain ⟨s, hs⟩ := hM fixedPair (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (fun _ => x) x x
  simp only [eval, pushValue] at hs
  have hxs : E x s := (hs x).2 (Or.inl rfl)
  obtain ⟨y, hys, hdisj⟩ := hM fixedFoundation (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))) (fun _ => x) s ⟨x, hxs⟩
  simp only [eval, pushValue] at hys hdisj
  rcases (hs y).1 hys with hyx | hyx <;> (rw [hyx] at hdisj; exact hdisj x hxx hxs)

private theorem numCodePair_exists (k : NatV V E) :
    ∃ r11 r12 : NatV V E, NumCodePair V E hNE hM k r11 r12 := by
  let body : Formula := .ex (.ex (fNC 2 1 0 3))
  have hb : Bound body 9 :=
    bound_fNumCodePair 2 1 0 3 4 5 6 7 8 9 10 11 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hres := omega_ind V E hNE hM 8 body hb (ncParams V E hNE hM)
    (fun z hz => by
      have hzEq : z = (numV V E hNE hM 0).val := empty_uniq V E hNE hM hz (numV_spec V E hNE hM 0)
      have hzNat : NatObject E z := hzEq ▸ (numV V E hNE hM 0).2
      obtain ⟨z', hsz', _⟩ := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.1 z hzNat
      have hfEmpty : FunctionOn E z z := ⟨fun x hx => absurd hx (hz x), fun p hp => absurd hp (hz p)⟩
      obtain ⟨f1, hf1, _, hat1⟩ := functionOn_extend V E hNE hM hzNat hfEmpty hsz'
      obtain ⟨f2, hf2, _, hat2⟩ := functionOn_extend V E hNE hM hzNat hfEmpty hsz'
      refine ⟨(numV V E hNE hM (N11 0)).val, (numV V E hNE hM (N12 0)).val, ?_⟩
      refine (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mpr ?_
      refine ⟨(numV V E hNE hM (N11 0)).2, (numV V E hNE hM (N12 0)).2, z', f1, f2, z, hz, hsz', hf1, hf2,
        hat1, hat2, hat1, hat2, ?_, fun i hi => absurd hi (hz i)⟩
      intro i hi a1 a2 ha1 ha2
      have hiz : i = z := by
        rcases (hsz' i).mp hi with h | h
        · exact absurd h (hz i)
        · exact h
      subst hiz
      obtain ⟨_, _, huniq1⟩ := hf1.1 i hi
      obtain ⟨_, _, huniq2⟩ := hf2.1 i hi
      have heq1 : a1 = (numV V E hNE hM (N11 0)).val := (huniq1 a1 ha1).trans (huniq1 _ hat1).symm
      have heq2 : a2 = (numV V E hNE hM (N12 0)).val := (huniq2 a2 ha2).trans (huniq2 _ hat2).symm
      exact ⟨heq1 ▸ (numV V E hNE hM (N11 0)).2, heq2 ▸ (numV V E hNE hM (N12 0)).2⟩)
    (fun m m' hm hsm ih => by
      obtain ⟨r11, r12, hr⟩ := ih
      obtain ⟨hr11, hr12, m1, f1, f2, z, hz, hsm1, hf1, hf2, ha01, ha02, ham1, ham2, hnat, hstep⟩ :=
        (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mp hr
      have hm1Eq : m1 = m' := succ_uniq V E hNE hM hsm1 hsm
      rw [hm1Eq] at hf1 hf2 hnat
      have hm'Nat : NatObject E m' := by
        obtain ⟨w, hsw, hwn⟩ := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.1 m hm
        exact succ_uniq V E hNE hM hsw hsm ▸ hwn
      obtain ⟨m'', hsm'', _⟩ := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.1 m' hm'Nat
      let b11V := stepNV V E hNE hM (numV V E hNE hM 12) (D_lblV V E hNE hM 12) (S_lblV V E hNE hM 12 11) ⟨r12, hr12⟩
      let b12V := stepNV V E hNE hM (numV V E hNE hM 11) (D_lblV V E hNE hM 11) (S_lblV V E hNE hM 11 12) ⟨r11, hr11⟩
      obtain ⟨f1', hf1', hpres1, hat1'⟩ := functionOn_extend V E hNE hM hm'Nat hf1 hsm''
      obtain ⟨f2', hf2', hpres2, hat2'⟩ := functionOn_extend V E hNE hM hm'Nat hf2 hsm''
      have hzm' : E z m' := (hsm z).mpr (nat_zero_le V E hNE hM hm hz)
      refine ⟨b11V.val, b12V.val, ?_⟩
      refine (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mpr ?_
      refine ⟨b11V.2, b12V.2, m'', f1', f2', z, hz, hsm'', hf1', hf2',
        (hpres1 z _ hzm').mpr ha01, (hpres2 z _ hzm').mpr ha02, hat1', hat2', ?_, ?_⟩
      · intro i hi a1 a2 ha1 ha2
        rcases (hsm'' i).mp hi with hlt | rfl
        · exact hnat i hlt a1 a2 ((hpres1 i a1 hlt).mp ha1) ((hpres2 i a2 hlt).mp ha2)
        · obtain ⟨_, _, hu1⟩ := hf1'.1 i hi
          obtain ⟨_, _, hu2⟩ := hf2'.1 i hi
          have e1 : a1 = b11V.val := (hu1 a1 ha1).trans (hu1 _ hat1').symm
          have e2 : a2 = b12V.val := (hu2 a2 ha2).trans (hu2 _ hat2').symm
          exact ⟨e1 ▸ b11V.2, e2 ▸ b12V.2⟩
      · intro i hi
        rcases (hsm i).mp hi with hlt | heq
        · obtain ⟨i', a11, a12, b11, b12, hsi, h1i, h2i, h1i', h2i', hs1, hs2⟩ := hstep i hlt
          have him' : E i m' := (hsm i).mpr (Or.inl hlt)
          have hi'm' : E i' m' := by
            have hiNat := nat_mem_nat V E hNE hM hm hlt
            obtain ⟨w, hsw, hwn⟩ := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.1 i hiNat
            have hi'Nat : NatObject E i' := succ_uniq V E hNE hM hsw hsi ▸ hwn
            rcases nat_trich V E hNE hM hi'Nat hm with h1 | heqim | h2
            · exact (hsm i').mpr (Or.inl h1)
            · rw [heqim]; exact (hsm m).mpr (Or.inr rfl)
            · rcases (hsi m).mp h2 with hmi | rfl
              · exact absurd (nat_trans V E hNE hM hiNat hlt hmi) (mem_irrefl V E hNE hM i)
              · exact absurd hlt (mem_irrefl V E hNE hM m)
          exact ⟨i', a11, a12, b11, b12, hsi, (hpres1 i _ him').mpr h1i, (hpres2 i _ him').mpr h2i,
            (hpres1 i' _ hi'm').mpr h1i', (hpres2 i' _ hi'm').mpr h2i', hs1, hs2⟩
        · rw [heq]
          exact ⟨m', r11, r12, b11V.val, b12V.val, hsm,
            (hpres1 m _ ((hsm m).mpr (Or.inr rfl))).mpr ham1,
            (hpres2 m _ ((hsm m).mpr (Or.inr rfl))).mpr ham2,
            hat1', hat2', ⟨hr12, rfl⟩, ⟨hr11, rfl⟩⟩)
    k.val k.2
  obtain ⟨r11, r12, hr⟩ := hres
  have ⟨hr11, hr12, _⟩ := (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mp hr
  exact ⟨⟨r11, hr11⟩, ⟨r12, hr12⟩, hr⟩

private theorem numCodePair_uniq (k r11 r12 r11' r12' : NatV V E)
    (h1 : NumCodePair V E hNE hM k r11 r12) (h2 : NumCodePair V E hNE hM k r11' r12') :
    r11 = r11' ∧ r12 = r12' := by
  obtain ⟨_, _, k1, f1, f2, z1, hz1, hsk1, hf1, hf2, ha01, ha02, hak1, hak2, hnat1, hstep1⟩ :=
    (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mp h1
  obtain ⟨_, _, k2, g1, g2, z2, hz2, hsk2, hg1, hg2, hb01, hb02, hbk1, hbk2, hnat2, hstep2⟩ :=
    (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mp h2
  simp only [pushValue] at hsk1 hak1 hak2 hstep1 hsk2 hbk1 hbk2 hstep2
  have hkEq : k2 = k1 := succ_uniq V E hNE hM hsk2 hsk1
  have hzEq : z2 = z1 := empty_uniq V E hNE hM hz2 hz1
  rw [hkEq] at hg1 hg2 hsk2 hnat2
  rw [hzEq] at hb01 hb02
  let body : Formula :=
    .imp (.mem 0 1)
      (.all (.and (fIff (fAt 3 1 0) (fAt 5 1 0)) (fIff (fAt 4 1 0) (fAt 6 1 0))))
  have hb : Bound body 6 :=
    ⟨⟨by omega, by omega⟩,
     ⟨⟨⟨bound_fAt 3 1 0 7 (by omega) (by omega) (by omega), bound_fAt 5 1 0 7 (by omega) (by omega) (by omega)⟩,
       ⟨bound_fAt 5 1 0 7 (by omega) (by omega) (by omega), bound_fAt 3 1 0 7 (by omega) (by omega) (by omega)⟩⟩,
      ⟨⟨bound_fAt 4 1 0 7 (by omega) (by omega) (by omega), bound_fAt 6 1 0 7 (by omega) (by omega) (by omega)⟩,
       ⟨bound_fAt 6 1 0 7 (by omega) (by omega) (by omega), bound_fAt 4 1 0 7 (by omega) (by omega) (by omega)⟩⟩⟩⟩
  let params : Nat → V
    | 0 => k1
    | 1 => f1
    | 2 => f2
    | 3 => g1
    | _ => g2
  have hind := omega_ind V E hNE hM 5 body hb params
    (fun z hz hzk => by
      have hzk' : E z k1 := hzk
      have hzz : z = z1 := empty_uniq V E hNE hM hz hz1
      rw [hzz] at hzk'
      intro x
      obtain ⟨_, _, hu_f1⟩ := hf1.1 z1 hzk'
      obtain ⟨_, _, hu_g1⟩ := hg1.1 z1 hzk'
      obtain ⟨_, _, hu_f2⟩ := hf2.1 z1 hzk'
      obtain ⟨_, _, hu_g2⟩ := hg2.1 z1 hzk'
      simp only [fIff, eval, eval_fAt, pushValue, params, hzz]
      exact ⟨⟨fun h => (hu_f1 x h).trans (hu_f1 _ ha01).symm ▸ hb01,
              fun h => (hu_g1 x h).trans (hu_g1 _ hb01).symm ▸ ha01⟩,
             ⟨fun h => (hu_f2 x h).trans (hu_f2 _ ha02).symm ▸ hb02,
              fun h => (hu_g2 x h).trans (hu_g2 _ hb02).symm ▸ ha02⟩⟩)
    (fun m m' hm hsm ih hm'k => by
      have hm'k' : E m' k1 := hm'k
      have hmk : E m k.val := by
        rcases (hsk1 m').mp hm'k' with hlt | heq
        · rcases nat_trich V E hNE hM hm k.2 with h1 | heqmk | h2
          · exact h1
          · rw [heqmk] at hsm
            exact absurd (nat_trans V E hNE hM k.2 ((hsm k.val).mpr (Or.inr rfl)) hlt) (mem_irrefl V E hNE hM k.val)
          · have hkm' : E k.val m' := (hsm k.val).mpr (Or.inl h2)
            exact absurd (nat_trans V E hNE hM k.2 hkm' hlt) (mem_irrefl V E hNE hM k.val)
        · rw [← heq]
          exact (hsm m).mpr (Or.inr rfl)
      have hmk1 : E m k1 := (hsk1 m).mpr (Or.inl hmk)
      have ihm := ih hmk1
      obtain ⟨i1, a11, a12, b11, b12, hsi1, hf1m, hf2m, hf1m', hf2m', ⟨hna12, hb11⟩, ⟨hna11, hb12⟩⟩ := hstep1 m hmk
      obtain ⟨i2, c11, c12, d11, d12, hsi2, hg1m, hg2m, hg1m', hg2m', ⟨hnc12, hd11⟩, ⟨hnc11, hd12⟩⟩ := hstep2 m hmk
      have hi1 : i1 = m' := succ_uniq V E hNE hM hsi1 hsm
      have hi2 : i2 = m' := succ_uniq V E hNE hM hsi2 hsm
      rw [hi1] at hf1m' hf2m'
      rw [hi2] at hg1m' hg2m'
      have hgc11 : At E g1 m a11 := by
        have := (ihm a11).1.1; simp only [eval, eval_fAt, pushValue, params] at this; exact this hf1m
      have hgc12 : At E g2 m a12 := by
        have := (ihm a12).2.1; simp only [eval, eval_fAt, pushValue, params] at this; exact this hf2m
      obtain ⟨_, _, hug1m⟩ := hg1.1 m hmk1
      obtain ⟨_, _, hug2m⟩ := hg2.1 m hmk1
      have ha11Eq : c11 = a11 := (hug1m c11 hg1m).trans (hug1m a11 hgc11).symm
      have ha12Eq : c12 = a12 := (hug2m c12 hg2m).trans (hug2m a12 hgc12).symm
      subst ha11Eq; subst ha12Eq
      have hb11Eq : d11 = b11 := hd11.trans hb11.symm
      have hb12Eq : d12 = b12 := hd12.trans hb12.symm
      rw [hb11Eq] at hg1m'; rw [hb12Eq] at hg2m'
      intro x
      obtain ⟨_, _, hu_f1⟩ := hf1.1 m' hm'k'
      obtain ⟨_, _, hu_g1⟩ := hg1.1 m' hm'k'
      obtain ⟨_, _, hu_f2⟩ := hf2.1 m' hm'k'
      obtain ⟨_, _, hu_g2⟩ := hg2.1 m' hm'k'
      simp only [fIff, eval, eval_fAt, pushValue, params]
      exact ⟨⟨fun h => (hu_f1 x h).trans (hu_f1 _ hf1m').symm ▸ hg1m',
              fun h => (hu_g1 x h).trans (hu_g1 _ hg1m').symm ▸ hf1m'⟩,
             ⟨fun h => (hu_f2 x h).trans (hu_f2 _ hf2m').symm ▸ hg2m',
              fun h => (hu_g2 x h).trans (hu_g2 _ hg2m').symm ▸ hf2m'⟩⟩)
    k.val k.2
  have hkk1 : E k.val k1 := (hsk1 k.val).mpr (Or.inr rfl)
  have h1k := hind hkk1
  have hgk1 : At E g1 k.val r11.val := by
    have := (h1k r11.val).1.1; simp only [eval, eval_fAt, pushValue, params] at this; exact this hak1
  have hgk2 : At E g2 k.val r12.val := by
    have := (h1k r12.val).2.1; simp only [eval, eval_fAt, pushValue, params] at this; exact this hak2
  obtain ⟨_, _, hug1⟩ := hg1.1 k.val hkk1
  obtain ⟨_, _, hug2⟩ := hg2.1 k.val hkk1
  exact ⟨Subtype.ext ((hug1 _ hgk1).trans (hug1 _ hbk1).symm),
         Subtype.ext ((hug2 _ hgk2).trans (hug2 _ hbk2).symm)⟩

private noncomputable def numCode11V (k : NatV V E) : NatV V E :=
  Classical.choose (numCodePair_exists V E hNE hM k)

private noncomputable def numCode12V (k : NatV V E) : NatV V E :=
  Classical.choose (Classical.choose_spec (numCodePair_exists V E hNE hM k))

private theorem numCodeV_spec (k : NatV V E) :
    NumCodePair V E hNE hM k (numCode11V V E hNE hM k) (numCode12V V E hNE hM k) :=
  Classical.choose_spec (Classical.choose_spec (numCodePair_exists V E hNE hM k))

private theorem numCodeV_eq_of {k r11 r12 : NatV V E} (h : NumCodePair V E hNE hM k r11 r12) :
    numCode11V V E hNE hM k = r11 ∧ numCode12V V E hNE hM k = r12 :=
  numCodePair_uniq V E hNE hM k _ _ r11 r12 (numCodeV_spec V E hNE hM k) h

private theorem numCodeV_zero :
    numCode11V V E hNE hM (numV V E hNE hM 0) = numV V E hNE hM (N11 0) ∧
    numCode12V V E hNE hM (numV V E hNE hM 0) = numV V E hNE hM (N12 0) := by
  obtain ⟨_, _, k', f1, f2, z, hz, hsk, hf1, hf2, ha01, ha02, hak1, hak2, _, _⟩ :=
    (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mp (numCodeV_spec V E hNE hM (numV V E hNE hM 0))
  have hz0 : z = (numV V E hNE hM 0).val := empty_uniq V E hNE hM hz (numV_spec V E hNE hM 0)
  rw [hz0] at ha01 ha02
  have hzk : E (numV V E hNE hM 0).val k' := (hsk _).mpr (Or.inr rfl)
  obtain ⟨_, _, hu1⟩ := hf1.1 _ hzk
  obtain ⟨_, _, hu2⟩ := hf2.1 _ hzk
  exact ⟨Subtype.ext ((hu1 _ hak1).trans (hu1 _ ha01).symm),
         Subtype.ext ((hu2 _ hak2).trans (hu2 _ ha02).symm)⟩

private theorem numCodeV_succ (k k' : NatV V E) (hsk : Succ E k.val k'.val) :
    numCode11V V E hNE hM k' = stepNV V E hNE hM (numV V E hNE hM 12) (D_lblV V E hNE hM 12) (S_lblV V E hNE hM 12 11) (numCode12V V E hNE hM k) ∧
    numCode12V V E hNE hM k' = stepNV V E hNE hM (numV V E hNE hM 11) (D_lblV V E hNE hM 11) (S_lblV V E hNE hM 11 12) (numCode11V V E hNE hM k) := by
  obtain ⟨hr11, hr12, m1, f1, f2, z, hz, hsm1, hf1, hf2, ha01, ha02, ham1, ham2, hnat, hstep⟩ :=
    (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mp (numCodeV_spec V E hNE hM k)
  have hm1Eq : m1 = k'.val := succ_uniq V E hNE hM hsm1 hsk
  rw [hm1Eq] at hf1 hf2 hnat
  obtain ⟨m'', hsm'', _⟩ := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.1 k'.val k'.2
  let b11V := stepNV V E hNE hM (numV V E hNE hM 12) (D_lblV V E hNE hM 12) (S_lblV V E hNE hM 12 11) (numCode12V V E hNE hM k)
  let b12V := stepNV V E hNE hM (numV V E hNE hM 11) (D_lblV V E hNE hM 11) (S_lblV V E hNE hM 11 12) (numCode11V V E hNE hM k)
  obtain ⟨f1', hf1', hpres1, hat1'⟩ := functionOn_extend V E hNE hM k'.2 hf1 hsm''
  obtain ⟨f2', hf2', hpres2, hat2'⟩ := functionOn_extend V E hNE hM k'.2 hf2 hsm''
  have hzk' : E z k'.val := (hsk z).mpr (nat_zero_le V E hNE hM k.2 hz)
  have hpair : NumCodePair V E hNE hM k' b11V b12V := by
    refine (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mpr ?_
    refine ⟨b11V.2, b12V.2, m'', f1', f2', z, hz, hsm'', hf1', hf2',
      (hpres1 z _ hzk').mpr ha01, (hpres2 z _ hzk').mpr ha02, hat1', hat2', ?_, ?_⟩
    · intro i hi a1 a2 ha1 ha2
      rcases (hsm'' i).mp hi with hlt | heq
      · exact hnat i hlt a1 a2 ((hpres1 i a1 hlt).mp ha1) ((hpres2 i a2 hlt).mp ha2)
      · rw [heq] at hi ha1 ha2
        obtain ⟨_, _, hu1⟩ := hf1'.1 k'.val hi
        obtain ⟨_, _, hu2⟩ := hf2'.1 k'.val hi
        have e1 : a1 = b11V.val := (hu1 a1 ha1).trans (hu1 _ hat1').symm
        have e2 : a2 = b12V.val := (hu2 a2 ha2).trans (hu2 _ hat2').symm
        exact ⟨e1 ▸ b11V.2, e2 ▸ b12V.2⟩
    · intro i hi
      rcases (hsk i).mp hi with hlt | heq
      · obtain ⟨i', a11, a12, b11, b12, hsi, h1i, h2i, h1i', h2i', hs1, hs2⟩ := hstep i hlt
        have hik' : E i k'.val := (hsk i).mpr (Or.inl hlt)
        have hi'k' : E i' k'.val := by
          have hiNat := nat_mem_nat V E hNE hM k.2 hlt
          obtain ⟨w, hsw, hwn⟩ := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.1 i hiNat
          have hi'Nat : NatObject E i' := succ_uniq V E hNE hM hsw hsi ▸ hwn
          rcases nat_trich V E hNE hM hi'Nat k.2 with h1 | rfl | h2
          · exact (hsk i').mpr (Or.inl h1)
          · exact (hsk k.val).mpr (Or.inr rfl)
          · rcases (hsi k.val).mp h2 with hki | rfl
            · exact absurd (nat_trans V E hNE hM hiNat hlt hki) (mem_irrefl V E hNE hM i)
            · exact absurd hlt (mem_irrefl V E hNE hM k.val)
        exact ⟨i', a11, a12, b11, b12, hsi, (hpres1 i _ hik').mpr h1i, (hpres2 i _ hik').mpr h2i,
          (hpres1 i' _ hi'k').mpr h1i', (hpres2 i' _ hi'k').mpr h2i', hs1, hs2⟩
      · rw [heq]
        exact ⟨k'.val, (numCode11V V E hNE hM k).val, (numCode12V V E hNE hM k).val, b11V.val, b12V.val, hsk,
          (hpres1 k.val _ ((hsk k.val).mpr (Or.inr rfl))).mpr ham1,
          (hpres2 k.val _ ((hsk k.val).mpr (Or.inr rfl))).mpr ham2,
          hat1', hat2', ⟨(numCode12V V E hNE hM k).2, rfl⟩, ⟨(numCode11V V E hNE hM k).2, rfl⟩⟩
  exact numCodeV_eq_of V E hNE hM hpair

private theorem numCodeV_std (n : Nat) :
    numCode11V V E hNE hM (numV V E hNE hM n) = numV V E hNE hM (N11 n) ∧
    numCode12V V E hNE hM (numV V E hNE hM n) = numV V E hNE hM (N12 n) := by
  induction n with
  | zero => exact numCodeV_zero V E hNE hM
  | succ m ih =>
    have hspec := numV_spec V E hNE hM (m + 1)
    obtain ⟨p, hp, hsp⟩ := hspec
    have hpEq : p = (numV V E hNE hM m).val := numeral_uniq V E hNE hM m hp (numV_spec V E hNE hM m)
    subst hpEq
    have ⟨h1, h2⟩ := numCodeV_succ V E hNE hM (numV V E hNE hM m) (numV V E hNE hM (m + 1)) hsp
    rw [ih.2] at h1; rw [ih.1] at h2
    refine ⟨?_, ?_⟩
    · rw [h1, N11_succ]; unfold stepNV D_lblV S_lblV
      rw [andCV_num, andCV_num, exCV_num]
    · rw [h2, N12_succ]; unfold stepNV D_lblV S_lblV
      rw [andCV_num, andCV_num, exCV_num]

private theorem N11_vac_ge13 (v : Nat) (hv : 13 ≤ v) (k : NatV V E) :
    (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM v) (numCode11V V E hNE hM k) ∧
    (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM v) (numCode12V V E hNE hM k) := by
  -- Params: 0..7 = ncParams, 8 = C_emptyV, 9 = numV v
  -- Inside body: 0 = k, 1..8 = ncParams, 9 = C_emptyV, 10 = numV v
  let body : Formula :=
    .all (.all (.imp (fNC 2 1 0 3) (.and (fVacUnder 11 12 1) (fVacUnder 11 12 0))))
  have hb : Bound body 11 :=
    ⟨bound_fNumCodePair 2 1 0 3 4 5 6 7 8 9 10 13 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
     bound_fVacUnder 11 12 1 13 (by omega) (by omega) (by omega),
     bound_fVacUnder 11 12 0 13 (by omega) (by omega) (by omega)⟩
  let params : Nat → V
    | 8 => (C_emptyV V E hNE hM).val
    | 9 => (numV V E hNE hM v).val
    | i => ncParams V E hNE hM i
  have hvacD12 := vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM v 12 (by omega) (by omega) (by omega))
  have hvacD11 := vac_to_vacUnder V E hNE hM (vac_D_lbl V E hNE hM v 11 (by omega) (by omega) (by omega))
  have hvacS12 := vac_to_vacUnder V E hNE hM (vac_chi V E hNE hM [12, 11, 10]
    (fun x hx => by simp at hx; omega) (J_trans 2 (fSucc 0 1))
    (bound_J_trans (fSucc 0 1) 2 3 (bound_fSucc 0 1 3 (by omega) (by omega)) (by omega))
    v (by omega) (by simp; omega))
  have hvacS11 := vac_to_vacUnder V E hNE hM (vac_chi V E hNE hM [11, 12, 10]
    (fun x hx => by simp at hx; omega) (J_trans 2 (fSucc 0 1))
    (bound_J_trans (fSucc 0 1) 2 3 (bound_fSucc 0 1 3 (by omega) (by omega)) (by omega))
    v (by omega) (by simp; omega))
  have toNC : ∀ (kv r11 r12 : NatV V E),
      eval E (fNC 2 1 0 3) (pushValue (pushValue (pushValue params kv.val) r11.val) r12.val) ↔
      NumCodePair V E hNE hM kv r11 r12 := fun kv r11 r12 =>
    eval_congr_bound E (fNC 2 1 0 3) 11 _ _
      (bound_fNumCodePair 2 1 0 3 4 5 6 7 8 9 10 11 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun i hi => by
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
        | _ + 11 => omega)
  have hind := omega_ind V E hNE hM 10 body hb params
    (fun z hz => by
      have hzEq : z = (numV V E hNE hM 0).val := empty_uniq V E hNE hM hz (numV_spec V E hNE hM 0)
      subst hzEq
      intro r11 r12 hnc
      have ⟨hr11, hr12, _⟩ := (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mp hnc
      have hnc' : NumCodePair V E hNE hM (numV V E hNE hM 0) ⟨r11, hr11⟩ ⟨r12, hr12⟩ :=
        (toNC (numV V E hNE hM 0) ⟨r11, hr11⟩ ⟨r12, hr12⟩).mp hnc
      have ⟨e1, e2⟩ := numCodeV_eq_of V E hNE hM hnc'
      have ⟨z1, z2⟩ := numCodeV_zero V E hNE hM
      have hr11Eq : (⟨r11, hr11⟩ : NatV V E) = numV V E hNE hM (N11 0) := e1.symm.trans z1
      have hr12Eq : (⟨r12, hr12⟩ : NatV V E) = numV V E hNE hM (N12 0) := e2.symm.trans z2
      have hv11 : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM v) (numV V E hNE hM (N11 0)) :=
        vac_to_vacUnder V E hNE hM (vac_chi V E hNE hM [11, 10] (fun x hx => by simp at hx; omega)
          (J_trans 1 (fEmpty 0)) (bound_J_trans (fEmpty 0) 1 2 (bound_fEmpty 0 2 (by omega)) (by omega)) v (by omega) (by simp; omega))
      have hv12 : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM v) (numV V E hNE hM (N12 0)) :=
        vac_to_vacUnder V E hNE hM (vac_chi V E hNE hM [12, 10] (fun x hx => by simp at hx; omega)
          (J_trans 1 (fEmpty 0)) (bound_J_trans (fEmpty 0) 1 2 (bound_fEmpty 0 2 (by omega)) (by omega)) v (by omega) (by simp; omega))
      rw [← hr11Eq] at hv11; rw [← hr12Eq] at hv12
      exact ⟨(eval_fVacUnder V E hNE hM 11 12 1 _ (C_emptyV V E hNE hM) (numV V E hNE hM v) ⟨r11, hr11⟩ rfl rfl rfl).mpr hv11,
             (eval_fVacUnder V E hNE hM 11 12 0 _ (C_emptyV V E hNE hM) (numV V E hNE hM v) ⟨r12, hr12⟩ rfl rfl rfl).mpr hv12⟩)
    (fun m m' hm hsm ih => by
      have hm'Nat : NatObject E m' := by
        obtain ⟨w, hsw, hwn⟩ := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.1 m hm
        exact succ_uniq V E hNE hM hsw hsm ▸ hwn
      let hmV : NatV V E := ⟨m, hm⟩
      let hm'V : NatV V E := ⟨m', hm'Nat⟩
      have ⟨ih1, ih2⟩ := ih (numCode11V V E hNE hM hmV).val (numCode12V V E hNE hM hmV).val
        ((toNC hmV _ _).mpr (numCodeV_spec V E hNE hM hmV))
      have hv1 := (eval_fVacUnder V E hNE hM 11 12 1 _ (C_emptyV V E hNE hM) (numV V E hNE hM v) (numCode11V V E hNE hM hmV) rfl rfl rfl).mp ih1
      have hv2 := (eval_fVacUnder V E hNE hM 11 12 0 _ (C_emptyV V E hNE hM) (numV V E hNE hM v) (numCode12V V E hNE hM hmV) rfl rfl rfl).mp ih2
      intro r11 r12 hnc
      have ⟨hr11, hr12, _⟩ := (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mp hnc
      have hnc' : NumCodePair V E hNE hM hm'V ⟨r11, hr11⟩ ⟨r12, hr12⟩ :=
        (toNC hm'V ⟨r11, hr11⟩ ⟨r12, hr12⟩).mp hnc
      have ⟨e1, e2⟩ := numCodeV_eq_of V E hNE hM hnc'
      have ⟨s1, s2⟩ := numCodeV_succ V E hNE hM hmV hm'V hsm
      have hr11Eq : (⟨r11, hr11⟩ : NatV V E) = stepNV V E hNE hM (numV V E hNE hM 12) (D_lblV V E hNE hM 12) (S_lblV V E hNE hM 12 11) (numCode12V V E hNE hM hmV) := e1.symm.trans s1
      have hr12Eq : (⟨r12, hr12⟩ : NatV V E) = stepNV V E hNE hM (numV V E hNE hM 11) (D_lblV V E hNE hM 11) (S_lblV V E hNE hM 11 12) (numCode11V V E hNE hM hmV) := e2.symm.trans s2
      have hEv := vac_C_empty V E hNE hM v (by omega)
      have hres1 : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM v) (stepNV V E hNE hM (numV V E hNE hM 12) (D_lblV V E hNE hM 12) (S_lblV V E hNE hM 12 11) (numCode12V V E hNE hM hmV)) :=
        (hilbSysV V E hNE hM).vacUnder_ex hEv (vac_C_empty V E hNE hM 12 (by omega))
          ((hilbSysV V E hNE hM).vacUnder_and hEv hvacD12 ((hilbSysV V E hNE hM).vacUnder_and hEv hv2 hvacS12))
      have hres2 : (hilbSysV V E hNE hM).VacUnder (C_emptyV V E hNE hM) (numV V E hNE hM v) (stepNV V E hNE hM (numV V E hNE hM 11) (D_lblV V E hNE hM 11) (S_lblV V E hNE hM 11 12) (numCode11V V E hNE hM hmV)) :=
        (hilbSysV V E hNE hM).vacUnder_ex hEv (vac_C_empty V E hNE hM 11 (by omega))
          ((hilbSysV V E hNE hM).vacUnder_and hEv hvacD11 ((hilbSysV V E hNE hM).vacUnder_and hEv hv1 hvacS11))
      exact ⟨(eval_fVacUnder V E hNE hM 11 12 1 _ (C_emptyV V E hNE hM) (numV V E hNE hM v) ⟨r11, hr11⟩ rfl rfl rfl).mpr (hr11Eq ▸ hres1),
             (eval_fVacUnder V E hNE hM 11 12 0 _ (C_emptyV V E hNE hM) (numV V E hNE hM v) ⟨r12, hr12⟩ rfl rfl rfl).mpr (hr12Eq ▸ hres2)⟩)
    k.val k.2
  have ⟨h1, h2⟩ := hind (numCode11V V E hNE hM k).val (numCode12V V E hNE hM k).val
    ((toNC k _ _).mpr (numCodeV_spec V E hNE hM k))
  exact ⟨(eval_fVacUnder V E hNE hM 11 12 1 _ (C_emptyV V E hNE hM) (numV V E hNE hM v) (numCode11V V E hNE hM k) rfl rfl rfl).mp h1,
         (eval_fVacUnder V E hNE hM 11 12 0 _ (C_emptyV V E hNE hM) (numV V E hNE hM v) (numCode12V V E hNE hM k) rfl rfl rfl).mp h2⟩

private theorem foldr_icV_num : ∀ (L : List Nat) (a : Nat),
    (L.map (numV V E hNE hM)).foldr (hilbSysV V E hNE hM).ic (numV V E hNE hM a) =
    numV V E hNE hM (L.foldr Ic a)
  | [], _ => rfl
  | g :: gs, a => by
    simp only [List.map_cons, List.foldr_cons]
    rw [foldr_icV_num gs a]
    exact icV_num V E hNE hM g (gs.foldr Ic a)

private theorem pack_step_abstract (v d s : Nat) (prev res : NatV V E)
    (hres : res = stepNV V E hNE hM (numV V E hNE hM v) (numV V E hNE hM d) (numV V E hNE hM s) prev) :
    ∃ vv dv sv a1 a2 n2 u2,
      Numeral E v vv ∧ Numeral E d dv ∧ Numeral E s sv ∧
      (∃ ns i1, CalcNc E sv ns ∧ CalcIc E prev.val ns i1 ∧ CalcNc E i1 a1) ∧
      (∃ na1 i2, CalcNc E a1 na1 ∧ CalcIc E dv na1 i2 ∧ CalcNc E i2 a2) ∧
      CalcNc E a2 n2 ∧ CalcUc E vv n2 u2 ∧ CalcNc E u2 res.val := by
  let S := hilbSysV V E hNE hM
  let vv := numV V E hNE hM v
  let dv := numV V E hNE hM d
  let sv := numV V E hNE hM s
  let a1 := S.andC prev sv
  let a2 := S.andC dv a1
  let n2 := S.nc a2
  let u2 := S.uc vv n2
  refine ⟨vv.val, dv.val, sv.val, a1.val, a2.val, n2.val, u2.val,
    numV_spec V E hNE hM v, numV_spec V E hNE hM d, numV_spec V E hNE hM s,
    ⟨(S.nc sv).val, (S.ic prev (S.nc sv)).val, ncV_spec V E hNE hM sv, icV_spec V E hNE hM prev (S.nc sv), ncV_spec V E hNE hM (S.ic prev (S.nc sv))⟩,
    ⟨(S.nc a1).val, (S.ic dv (S.nc a1)).val, ncV_spec V E hNE hM a1, icV_spec V E hNE hM dv (S.nc a1), ncV_spec V E hNE hM (S.ic dv (S.nc a1))⟩,
    ncV_spec V E hNE hM a2, ucV_spec V E hNE hM vv n2, ?_⟩
  rw [hres]; exact ncV_spec V E hNE hM u2

end Sigma1Part3B

private theorem D_lbl_def (v : Nat) : D_lbl v = chi [v, 10] (fDomE 1 0) := rfl
private theorem S_lbl_def (v w : Nat) : S_lbl v w = chi [v, w, 10] (J_trans 2 (fSucc 0 1)) := rfl

end SolSigma1Main

open PalomarZF207 PalomarZF207History PalomarZF207Calc PalomarZF207Internal PalomarZF207ChiGate SolSigma1Main in
theorem solution :
    (∀ n : Nat,
      PalomarZF207ChiGate.chi0 (PalomarZF207ChiGate.kappa (.ex (.and (PalomarZF207ChiGate.numForm n) PalomarZF207ChiGate.fArithProvC1Var))) =
      PalomarZF207Calc.Uc 10 (PalomarZF207Calc.Ic (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0))
        (PalomarZF207ChiGate.ExC 11 (PalomarZF207ChiGate.AndC (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.fDomE 1 0))
          (PalomarZF207ChiGate.AndC (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fNum n 0)))
            (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.J_trans 1 PalomarZF207ChiGate.fArithProvC1Var))))))) ∧
    (∀ (f : Formula) (env1 env2 : List Nat) (r : Nat → Nat),
      Bound f env1.length →
      (∀ i, i < env1.length → env2.getD (r i) 0 = env1.getD i 0) →
      (∀ i, i < env1.length → r i < env2.length) →
      PalomarZF207ChiGate.chi env2 (rename r f) = PalomarZF207ChiGate.chi env1 f) ∧
    (∀ (φ : Formula) (r : Nat → Nat) (e : Nat),
      rename r (PalomarZF207ChiGate.J_trans e φ) = PalomarZF207ChiGate.J_trans (r e) (rename r φ)) ∧
    (∀ (φ : Formula) (e n : Nat), Bound φ n → e < n → Bound (PalomarZF207ChiGate.J_trans e φ) n) ∧
    Bound PalomarZF207ChiGate.fArithProvC1Var 1 ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ (env : List Nat), (∀ x, x ∈ env → 10 ≤ x) →
      ∀ (θ : Formula), Bound θ env.length →
      ∀ (v : Nat), 10 ≤ v → v ∉ env →
      ∀ r : V, PalomarZF207History.Numeral E
        (PalomarZF207Calc.Ic (PalomarZF207ChiGate.chi env θ) (PalomarZF207Calc.Uc v (PalomarZF207ChiGate.chi env θ))) r →
        PalomarZF207ChiGate.InternalProvC E r) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∀ (env : List Nat), (∀ x, x ∈ env → 11 ≤ x) →
      ∀ (φ : Formula), Bound φ env.length →
      (∀ (V' : Type) (E' : V' → V' → Prop), Nonempty V' → Model E' → ∀ s : Nat → V', eval E' φ s) →
      ∀ r : V, PalomarZF207History.Numeral E
        ((env.map (fun w => PalomarZF207ChiGate.chi [w, 10] (PalomarZF207ChiGate.fDomE 1 0)) ++
          [PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)]).foldr
          PalomarZF207Calc.Ic
          (PalomarZF207ChiGate.chi (env ++ [10]) (PalomarZF207ChiGate.J_trans env.length φ))) r →
        PalomarZF207ChiGate.InternalProvC E r) ∧
    (∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      ∃ (n11 n12 : V → V) (fP : Formula) (ps : Nat → V),
        Bound fP 11 ∧
        (∀ k, PalomarZF207History.NatObject E k → PalomarZF207History.NatObject E (n11 k) ∧ PalomarZF207History.NatObject E (n12 k)) ∧
        (∀ k r11 r12, PalomarZF207History.NatObject E k →
          (eval E fP (pushValue (pushValue (pushValue ps k) r11) r12) ↔
            PalomarZF207History.NatObject E r11 ∧ PalomarZF207History.NatObject E r12 ∧ r11 = n11 k ∧ r12 = n12 k)) ∧
        (∀ m : Nat, ∀ km, PalomarZF207History.Numeral E m km →
          PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fNum m 0))) (n11 km) ∧
          PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [12, 10] (PalomarZF207ChiGate.J_trans 1 (PalomarZF207ChiGate.fNum m 0))) (n12 km)) ∧
        (∀ k k', PalomarZF207History.NatObject E k → PalomarZF207History.Succ E k k' →
          (∃ v12 d12 s1211 a1 a2 n2 u2,
            PalomarZF207History.Numeral E 12 v12 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [12, 10] (PalomarZF207ChiGate.fDomE 1 0)) d12 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [12, 11, 10] (PalomarZF207ChiGate.J_trans 2 (PalomarZF207ChiGate.fSucc 0 1))) s1211 ∧
            (∃ ns i1, PalomarZF207Internal.CalcNc E s1211 ns ∧ PalomarZF207Internal.CalcIc E (n12 k) ns i1 ∧ PalomarZF207Internal.CalcNc E i1 a1) ∧
            (∃ na1 i2, PalomarZF207Internal.CalcNc E a1 na1 ∧ PalomarZF207Internal.CalcIc E d12 na1 i2 ∧ PalomarZF207Internal.CalcNc E i2 a2) ∧
            PalomarZF207Internal.CalcNc E a2 n2 ∧ PalomarZF207Internal.CalcUc E v12 n2 u2 ∧ PalomarZF207Internal.CalcNc E u2 (n11 k')) ∧
          (∃ v11 d11 s1112 a1 a2 n2 u2,
            PalomarZF207History.Numeral E 11 v11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, 10] (PalomarZF207ChiGate.fDomE 1 0)) d11 ∧
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [11, 12, 10] (PalomarZF207ChiGate.J_trans 2 (PalomarZF207ChiGate.fSucc 0 1))) s1112 ∧
            (∃ ns i1, PalomarZF207Internal.CalcNc E s1112 ns ∧ PalomarZF207Internal.CalcIc E (n11 k) ns i1 ∧ PalomarZF207Internal.CalcNc E i1 a1) ∧
            (∃ na1 i2, PalomarZF207Internal.CalcNc E a1 na1 ∧ PalomarZF207Internal.CalcIc E d11 na1 i2 ∧ PalomarZF207Internal.CalcNc E i2 a2) ∧
            PalomarZF207Internal.CalcNc E a2 n2 ∧ PalomarZF207Internal.CalcUc E v11 n2 u2 ∧ PalomarZF207Internal.CalcNc E u2 (n12 k'))) ∧
        (∀ v : Nat, 13 ≤ v → ∀ k, PalomarZF207History.NatObject E k →
          ∀ vc e0 u1 i1 r1 u2 i2 r2,
            PalomarZF207History.Numeral E v vc →
            PalomarZF207History.Numeral E (PalomarZF207ChiGate.chi [10] (PalomarZF207ChiGate.fEmpty 0)) e0 →
            PalomarZF207Internal.CalcUc E vc (n11 k) u1 → PalomarZF207Internal.CalcIc E (n11 k) u1 i1 → PalomarZF207Internal.CalcIc E e0 i1 r1 →
            PalomarZF207Internal.CalcUc E vc (n12 k) u2 → PalomarZF207Internal.CalcIc E (n12 k) u2 i2 → PalomarZF207Internal.CalcIc E e0 i2 r2 →
            PalomarZF207ChiGate.InternalProvC E r1 ∧ PalomarZF207ChiGate.InternalProvC E r2)) := by
  refine ⟨chi0_kappa_box, chi_rename_eq, rename_J_trans, bound_J_trans, bound_fArithProvC1Var, ?_, ?_, ?_⟩
  · intro V E hNE hM env henv θ hθ v hv hvnot r hr
    have hvac := vac_chi V E hNE hM env henv θ hθ v hv hvnot
    have heq : r = ((hilbSysV V E hNE hM).ic (numV V E hNE hM (chi env θ))
        ((hilbSysV V E hNE hM).uc (numV V E hNE hM v) (numV V E hNE hM (chi env θ)))).val := by
      dsimp only [hilbSysV]
      rw [ucV_num, icV_num]
      exact numeral_uniq V E hNE hM _ hr (numV_spec V E hNE hM _)
    exact heq ▸ hvac
  · intro V E hNE hM env henv φ hφ hvalid r hr
    have hctx := zf_to_V_ctx V E hNE hM env henv φ hφ hvalid
    let L : List Nat := env.map (fun w => chi [w, 10] (fDomE 1 0)) ++ [chi [10] (fEmpty 0)]
    have hmap : L.map (numV V E hNE hM) = env.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM] := by
      simp only [L, List.map_append, List.map_map, List.map_cons, List.map_nil]
      rfl
    have heq : r = ((env.map (D_lblV V E hNE hM) ++ [C_emptyV V E hNE hM]).foldr
        (hilbSysV V E hNE hM).ic (numV V E hNE hM (chi (env ++ [10]) (J_trans env.length φ)))).val := by
      rw [← hmap, foldr_icV_num V E hNE hM L (chi (env ++ [10]) (J_trans env.length φ))]
      exact numeral_uniq V E hNE hM _ hr (numV_spec V E hNE hM _)
    exact heq ▸ hctx
  · intro V E hNE hM
    classical
    let n11 : V → V := fun x => if hx : NatObject E x then (numCode11V V E hNE hM ⟨x, hx⟩).val else x
    let n12 : V → V := fun x => if hx : NatObject E x then (numCode12V V E hNE hM ⟨x, hx⟩).val else x
    refine ⟨n11, n12, fNC 2 1 0 3, ncParams V E hNE hM, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact bound_fNumCodePair 2 1 0 3 4 5 6 7 8 9 10 11 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · intro k hk
      simp only [n11, n12, dif_pos hk]
      exact ⟨(numCode11V V E hNE hM ⟨k, hk⟩).2, (numCode12V V E hNE hM ⟨k, hk⟩).2⟩
    · intro k r11 r12 hk
      simp only [n11, n12, dif_pos hk]
      constructor
      · intro h
        have ⟨hr11, hr12, _⟩ := (eval_fNC_iff V E hNE hM 2 1 0 3 _ rfl rfl rfl rfl rfl rfl rfl rfl).mp h
        have ⟨e1, e2⟩ := numCodeV_eq_of V E hNE hM (k := ⟨k, hk⟩) (r11 := ⟨r11, hr11⟩) (r12 := ⟨r12, hr12⟩) h
        exact ⟨hr11, hr12, (congrArg Subtype.val e1).symm, (congrArg Subtype.val e2).symm⟩
      · rintro ⟨_, _, rfl, rfl⟩
        exact numCodeV_spec V E hNE hM ⟨k, hk⟩
    · intro m km hkm
      have hkmEq : km = (numV V E hNE hM m).val := numeral_uniq V E hNE hM m hkm (numV_spec V E hNE hM m)
      have hkmNat : NatObject E km := hkmEq ▸ (numV V E hNE hM m).2
      simp only [n11, n12, dif_pos hkmNat]
      have hsub : (⟨km, hkmNat⟩ : NatV V E) = numV V E hNE hM m := Subtype.ext hkmEq
      rw [hsub]
      have ⟨h1, h2⟩ := numCodeV_std V E hNE hM m
      rw [h1, h2]
      exact ⟨numV_spec V E hNE hM (N11 m), numV_spec V E hNE hM (N12 m)⟩
    · intro k k' hk hsk
      have hk'Nat : NatObject E k' := by
        obtain ⟨w, hsw, hwn⟩ := (internal_calc_arith_sys V E hNE hM).2.2.2.2.1.2.2.1 k hk
        exact succ_uniq V E hNE hM hsw hsk ▸ hwn
      simp only [n11, n12, dif_pos hk, dif_pos hk'Nat]
      have ⟨hs1, hs2⟩ := numCodeV_succ V E hNE hM ⟨k, hk⟩ ⟨k', hk'Nat⟩ hsk
      refine ⟨?_, ?_⟩
      · exact pack_step_abstract V E hNE hM 12 (chi [12, 10] (fDomE 1 0)) (chi [12, 11, 10] (J_trans 2 (fSucc 0 1)))
          (numCode12V V E hNE hM ⟨k, hk⟩) (numCode11V V E hNE hM ⟨k', hk'Nat⟩)
          (by rw [← D_lbl_def 12, ← S_lbl_def 12 11]; exact hs1)
      · exact pack_step_abstract V E hNE hM 11 (chi [11, 10] (fDomE 1 0)) (chi [11, 12, 10] (J_trans 2 (fSucc 0 1)))
          (numCode11V V E hNE hM ⟨k, hk⟩) (numCode12V V E hNE hM ⟨k', hk'Nat⟩)
          (by rw [← D_lbl_def 11, ← S_lbl_def 11 12]; exact hs2)
    · intro v hv k hk vc e0 u1 i1 r1 u2 i2 r2 hvc he0 hu1 hi1 hr1 hu2 hi2 hr2
      simp only [n11, n12, dif_pos hk] at hu1 hi1 hu2 hi2
      have hvcEq : vc = (numV V E hNE hM v).val := numeral_uniq V E hNE hM v hvc (numV_spec V E hNE hM v)
      have he0Eq : e0 = (C_emptyV V E hNE hM).val := numeral_uniq V E hNE hM C_empty he0 (numV_spec V E hNE hM C_empty)
      subst hvcEq; subst he0Eq
      have ⟨hv1, hv2⟩ := N11_vac_ge13 V E hNE hM v hv ⟨k, hk⟩
      have hu1Eq := calcUc_uniq V E hNE hM hu1 (ucV_spec V E hNE hM (numV V E hNE hM v) (numCode11V V E hNE hM ⟨k, hk⟩))
      subst hu1Eq
      have hi1Eq := calcIc_uniq V E hNE hM hi1 (icV_spec V E hNE hM (numCode11V V E hNE hM ⟨k, hk⟩) _)
      subst hi1Eq
      have hr1Eq := calcIc_uniq V E hNE hM hr1 (icV_spec V E hNE hM (C_emptyV V E hNE hM) _)
      subst hr1Eq
      have hu2Eq := calcUc_uniq V E hNE hM hu2 (ucV_spec V E hNE hM (numV V E hNE hM v) (numCode12V V E hNE hM ⟨k, hk⟩))
      subst hu2Eq
      have hi2Eq := calcIc_uniq V E hNE hM hi2 (icV_spec V E hNE hM (numCode12V V E hNE hM ⟨k, hk⟩) _)
      subst hi2Eq
      have hr2Eq := calcIc_uniq V E hNE hM hr2 (icV_spec V E hNE hM (C_emptyV V E hNE hM) _)
      subst hr2Eq
      exact ⟨hv1, hv2⟩
