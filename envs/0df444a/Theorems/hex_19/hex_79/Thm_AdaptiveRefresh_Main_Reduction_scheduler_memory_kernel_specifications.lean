-- Prove2me | Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_memory_kernel_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T20:46:15.965837+00:00
-- url     : https://prove2.me/theorems/197969a7-7d43-5236-8ef0-4d718928393f
-- title:
--   Address arithmetic, capacity initialization, and memory framing for the expander scheduler
-- statement:
--   The address calculation maps each context to a distinct residue, and the width routine returns enough bits to index the capacity. The instruction and store-list lemmas specify the changed cell and the registers, contexts, and prefix cells preserved by the operation.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_memory_kernel_specifications :
  (∀ (bits context address : ℕ),
    address ≤ contextAddress bits context address) ∧
  (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) ∧
  (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) ∧
  (∀ {A : Type*} (bank : ℕ → A)
    {bits ctx address other : ℕ} (hctx : ctx < 2 ^ bits) (hOther : other < 2 ^ bits)
    (value : A) (i : ℕ),
    Function.update bank (contextAddress bits ctx address) value (contextAddress bits other i) =
      if other = ctx ∧ i = address then value else bank (contextAddress bits other i)) ∧
  (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) ∧
  (∀ (realBank store : Bool) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false),
    let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then s.nm a else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then s.rm a else s.rr 7) ∧
      t.nm = (if !realBank && store then Function.update s.nm a (s.nr 7) else s.nm) ∧
      t.rm = (if realBank && store then Function.update s.rm a (s.rr 7) else s.rm)) ∧
  (∀ (capacity : ℕ),
    capacity < 2 ^ capacityBits capacity) ∧
  (∀ (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let b := capacityBits (s.nr 0)
    let t := (arithmeticStep capacityBitsCode)^[5 * b + 6] s
    t.pc = 10 ∧ t.halted = false ∧ t.nr 2 = b ∧ t.rr 2 = (b : ℝ) ∧ t.rr 0 = s.rr 0) ∧
  (∀ (m : ℕ),
    logCapacity m ≤ 2 * (capacityBits (max 2 m) : ℝ)) ∧
  (∀ (m : ℕ),
    (capacityBits (max 2 m) : ℝ) ≤ 1 + Real.log (max 2 m : ℕ) / Real.log 2) ∧
  (∀ {m d context : ℕ}
    (h : context < (max 2 m) ^ d),
    context < 2 ^ (capacityBits (max 2 m) * d)) ∧
  (∀ {A : Type*} (bank : ℕ → A) (value : A)
    {offset bits context address other : ℕ}
    (hContext : context < 2 ^ bits) (hOther : other < 2 ^ bits),
    contextBankView (Function.update bank (contextAddress bits context (offset + address)) value)
        offset bits other =
      if other = context then Function.update (contextBankView bank offset bits other) address value
      else contextBankView bank offset bits other) ∧
  (∀ {A : Type*} (bank : ℕ → A) (value : A)
    {offset bits context address i : ℕ} (hi : i < offset),
    Function.update bank (contextAddress bits context (offset + address)) value i = bank i) ∧
  (∀ {A : Type*} (offset bits context : ℕ) (bank : ℕ → A)
    (stores : List (ContextStore A)) (hc : context < 2 ^ bits)
    (hStores : ∀ s ∈ stores, s.context < 2 ^ bits ∧ context ≠ s.context),
    contextBankView (executeContextStores offset bits bank stores) offset bits context =
      contextBankView bank offset bits context) := by sorry

end AdaptiveRefresh.Main.Reduction
