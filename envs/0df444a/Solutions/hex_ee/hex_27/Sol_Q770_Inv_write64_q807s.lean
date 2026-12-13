-- Prove2me | solution 1 for Q770.Inv.write64_q807s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T18:44:33.260776+00:00
-- url     : https://prove2.me/submissions/427eef80-df34-4a87-89cf-6c424b6fe782

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_f2.hex_32.Def_Q807S000

section
-- module Solutions.Q807S.Q770.SysStep
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

theorem read8_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Mem.write8 Mem.read8
  by_cases h : b = a <;> simp [h]

theorem perm_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm b = m.perm b := by
  unfold Mem.write8 Mem.perm
  by_cases h : b = a
  · subst h
    simp only [if_true]
    cases hc : m.cells b with
    | none => rfl
    | some x =>
      obtain ⟨y, z⟩ := x
      cases y <;> rfl
  · simp [h]

theorem vmMeta_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) (h : m.metaReadable a = true) :
    (m.write8 a v).vmMeta b = m.vmMeta b := by
  unfold Mem.write8 Mem.vmMeta
  by_cases hb : b = a
  · subst hb
    simp only [if_true]
    unfold Mem.metaReadable at h
    cases hc : m.cells b with
    | none => rfl
    | some x =>
      obtain ⟨y, z⟩ := x
      cases y with
      | none => rfl
      | some pv =>
        obtain ⟨p, ⟨lf, an⟩⟩ := pv
        rw [hc] at h
        have : lf = false := by
          cases lf
          · rfl
          · exact absurd h (by simp [VmMeta.readable])
        subst this
        rfl
  · simp [hb]

theorem metaReadable_eq (m m' : Memory) (a : BitVec 64) (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h
  unfold Mem.metaReadable
  revert h
  rcases m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
  rcases m.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;> intro h <;>
  first
    | rfl
    | (cases h; rfl)
    | exact absurd h (by simp)

theorem Inv.write8 {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 8) (ha : F a) :
    Inv F m₀ (m.write8 a v) := by
  have hr : m.metaReadable a = true := by
    rw [metaReadable_eq m₀ m a (h.2.1 a)]; exact (hF a ha).2
  refine ⟨fun b => ?_, fun b => ?_, fun b hb => ?_⟩
  · rw [perm_write8]; exact h.1 b
  · rw [vmMeta_write8 _ _ _ _ hr]; exact h.2.1 b
  · rw [read8_write8, if_neg (fun e => hb (by rw [e]; exact ha))]; exact h.2.2 b hb

theorem Inv.write64_q807s_oai {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 64)
    (ha : ∀ i, i < 8 → F (a + BitVec.ofNat 64 i)) :
    Inv F m₀ (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((h.write8 hF _ _ (ha 0 (by omega))).write8 hF _ _ (ha 1 (by omega))).write8 hF _ _
    (ha 2 (by omega))).write8 hF _ _ (ha 3 (by omega))).write8 hF _ _ (ha 4 (by omega))).write8 hF _ _
    (ha 5 (by omega))).write8 hF _ _ (ha 6 (by omega))).write8 hF _ _ (ha 7 (by omega)))

/-! ## 64-bit loads after stores -/

/-! ## States -/

/-! ## Instruction forms -/

end Q770
end

theorem solution : type_of% @Q770.Inv.write64_q807s_oai := @Q770.Inv.write64_q807s_oai
