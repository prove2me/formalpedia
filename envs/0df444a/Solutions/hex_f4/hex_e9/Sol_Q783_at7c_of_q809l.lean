-- Prove2me | solution 1 for Q783.at7c_of_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:43.570618+00:00
-- url     : https://prove2.me/submissions/b182ede3-ad95-471e-baf5-a07f4ed1f1ab

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_ce.hex_53.Thm_Q772_inbuf_off_q809l
import Theorems.hex_e7.hex_96.Thm_Q783_Ctx_facts_q809l
import Theorems.hex_73.hex_2b.Thm_Q783_readBytes_congr_q809l

section
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩


end Q772
end

section
-- module Solutions.Q809L.Q783.ChWrapPro
/-!
# q783: the prologue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

/-- The state after the prologue, from its facts. -/
theorem at7c_of_q809l_oai {ra keyp : BitVec 64} (hE : Ctx p sp0 E ra) (R : Bool → RegFile)
    (M : Bool → Memory) (ps : Bool → PState)
    (hR : ∀ b (i : BitVec 5), 24 < i.toNat → i.toNat ≠ 29 → (R b).read i = (E b).regs.read i)
    (h19 : ∀ b, (R b).read 19 = keyp) (h20 : ∀ b, (R b).read 20 = p.arg.out)
    (h21 : ∀ b, (R b).read 21 = p.arg.inp) (h22 : ∀ b, (R b).read 22 = len64 p.arg.n)
    (h29 : ∀ b, (R b).read 29 = sp0 - 0x40#64)
    (h5 : ∀ b, ((R b).read 5).setWidth 32 = p.arg.ctr)
    (hw : ∀ b, Wrote (stackBelow p.stackLo sp0) (E b).mem (M b))
    (hsave : ∀ b, SaveOk sp0 (E b) (M b))
    (hnc : ∀ b, readBytes (M b) (sp0 - 0x4c#64) 12 = readBytes (E b).mem p.arg.nonce 12)
    (hkey : ∀ b, BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
      readBytes (M b) keyp 32 = readBytes (E b).mem p.arg.key 32)
    (hkp : keyp = p.arg.key ∨ keyp = sp0 - 0x70#64)
    (hcw : ∀ b, readLe (M b) (sp0 - 0x50#64) 4 = p.arg.ctr.toNat) :
    At7c p sp0 E (tw (fun b => { E b with sp := sp0 - 0x70#64 }) R M 0x1004c7c#64 ps) keyp := by
  have F := hE.facts_q809l
  have keep : ∀ b a, ¬ stackBelow p.stackLo sp0 a → (M b).read8 a = (E b).mem.read8 a :=
    fun b a h => (hw b).rd a h
  obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hE.low
  refine ⟨⟨hE.run, hE.dit, fun b => rfl, fun b => (hw b).mono (fun a h => Or.inr h), fun b => rfl,
    fun b => rfl, fun b i h1 h2 => hR b i h1 (by omega), fun b i _ _ => rfl, hsave, h29, h19, hnc,
    hkey, fun b => ?_, fun b _ => ?_, hkp, ⟨fun i hi => ?_, fun i hi => lvl i (fun h => hi (Or.inl h)),
      fun i hi => (hi trivial).elim, fun h => (h trivial).elim, fun a => ?_, fun a => ?_,
      fun a ha => ?_, rfl, rfl, ltp, lfpsr, ldit, lexcl, lst, los⟩, Nat.zero_le _⟩,
    fun b => rfl, h20, h21, h22, hcw, h5⟩
  · refine readBytes_congr_q809l (fun j hj => keep b _ (F.nsInp _ ?_))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inbuf_off_q809l F.inpB (by omega)
  · simp [outSoFar, readBytes, chacha20Encrypt]
  · have hi' : 24 < i.toNat ∧ i.toNat ≠ 29 ∧ i.toNat ≠ 30 ∧ ¬ p.sec.regs i := by
      simp only [Sloop, not_or] at hi
      exact ⟨by omega, by omega, by omega, hi.2.2.2⟩
    show (R false).read i = (R true).read i
    rw [hR false i hi'.1 hi'.2.1, hR true i hi'.1 hi'.2.1]
    exact lr i hi'.2.2.2
  · show (M false).perm a = (M true).perm a
    rw [(hw false).perm, (hw true).perm]; exact lperm a
  · show (M false).vmMeta a = (M true).vmMeta a
    rw [(hw false).vm, (hw true).vm]; exact lvm a
  · show (M false).read8 a = (M true).read8 a
    have hs : ¬ stackBelow p.stackLo sp0 a := fun h => ha (Or.inr (Or.inr h))
    rw [keep false a hs, keep true a hs]; exact lmem a (fun h => ha (Or.inl h))

end Q783
end

theorem solution : type_of% @Q783.at7c_of_q809l_oai := @Q783.at7c_of_q809l_oai
