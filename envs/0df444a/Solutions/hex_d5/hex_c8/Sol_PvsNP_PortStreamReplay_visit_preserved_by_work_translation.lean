-- Prove2me | solution 1 for PvsNP.PortStreamReplay.visit_preserved_by_work_translation
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:53:59.954383+00:00
-- url     : https://prove2.me/submissions/52100975-a946-4920-975c-1f7be8896a15

import Definitions.hex_c3.hex_7b.Def_MultiplePortTiledTrace

open PvsNP PvsNP.PortStreamReplay PvsNP.WorkBoundarySplice

set_option autoImplicit false

theorem solution {Port Read Q Γ : Type}
    [DecidableEq Port] {M : Program Port Read Q Γ} {word : Word Port Read}
    {mask : ℤ → Bool} {owner : Bool} {a b : Cursor Port Q Γ}
    {reads : List (Port × ℕ)} (delta : ℤ)
    (run : Segment M word mask owner a b reads) :
    let shifted (c : Cursor Port Q Γ) : Cursor Port Q Γ :=
      ⟨⟨c.work.state, c.work.head + delta, fun j => c.work.tape (j - delta)⟩, c.next⟩
    Segment M word (fun j => mask (j - delta)) owner (shifted a) (shifted b) reads := by
  let shifted (c : Cursor Port Q Γ) : Cursor Port Q Γ :=
    ⟨⟨c.work.state, c.work.head + delta, fun j => c.work.tape (j - delta)⟩, c.next⟩
  change Segment M word (fun j => mask (j - delta)) owner (shifted a) (shifted b) reads
  have tickShift {x y : Cursor Port Q Γ} {event : Option (Port × ℕ)}
      (h : tick M word x = some (y, event)) :
      tick M word (shifted x) = some (shifted y, event) := by
    cases command : M x.work.state (x.work.tape x.work.head) with
    | halt => simp [tick, command] at h
    | read p next =>
      simp only [tick, command, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [tick, shifted, command]
    | localStep q v d =>
      simp only [tick, command, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have headShift : d.shift (x.work.head + delta) = d.shift x.work.head + delta := by
        cases d <;> simp only [Motion.shift] <;> omega
      have tapeShift :
          write (fun j => x.work.tape (j - delta)) (x.work.head + delta) v =
            fun j => write x.work.tape x.work.head v (j - delta) := by
        funext j
        have atHead : j = x.work.head + delta ↔ j - delta = x.work.head := by omega
        simp only [write, atHead]
      simp [tick, shifted, command, headShift, tapeShift]
  induction run with
  | refl c => exact .refl (shifted c)
  | @next x y z scanned more inside event suffix ih =>
      have translatedInside : mask ((shifted x).work.head - delta) = owner := by
        simpa [shifted] using inside
      exact .next translatedInside (tickShift event) ih

#print axioms solution
