-- Prove2me | Theorems.hex_35.hex_3b.Thm_DynApproxIdx_Main_native_signature_record_build
-- name    : DynApproxIdx.Main.native_signature_record_build
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:28:51.779259+00:00
-- url     : https://prove2.me/theorems/353b8951-f853-5fb0-af8b-04762317ee1c
-- title:
--   Native persistent allocation for signature leaves and branching nodes
-- statement:
--   A leaf with three key words and an identifier, or a branching record for any two already allocated subtrees, can be built with thirteen bounded stores. The native fragment preserves earlier allocated nodes, exposes the new root to the native name search, and records the child pointers, subtree population, height and last key. The number of native steps per record is bounded by an absolute constant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent signature dictionaries and their balanced branching representation.

import Definitions.hex_07.hex_93.Def_DynApproxIdx_Main_SignatureArena

namespace DynApproxIdx.Main
open DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.NativeOrderedLookup DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_signature_record_build (R B top : ℕ) (s : NatState) :
    (∀ (k : Key) (n : ℕ), 128 ≤ top → top+13<R → n+1<R → B<R → below B k →
      s.mem 6=top → s.mem 7=(parts k).1 → s.mem 8=(parts k).2.1 → s.mem 9=(parts k).2.2 → s.mem 10=n →
      Built B R top leafCmd s (.tip k n)) ∧
    (∀ (a b : Bin) (l r ar : ℕ), B<R → ar<R → top+13<R → a.height<R → a.raw.entries.length+b.raw.entries.length<R →
      placed B R top s.mem l a → placed B R top s.mem r b →
      s.mem 6=top → s.mem 7=l → s.mem 8=r → s.mem 9=ar → Built B R top parentCmd s (.fork ar a b)) ∧
    (∀ (p : ℕ) (a : Bin), placed B R top s.mem p a → top≤R → stored B R s.mem p a.raw) ∧
    ∀ (σ w : ℕ) (cmd : Cmd) (a : Bin), R=cap σ → (cmd=leafCmd ∨ cmd=parentCmd) →
      Built B R top cmd s a → (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ → BitVec w) (pc : ℕ) (c : Config w), c.pc=pc → At P pc (cmd.emit.code pc) → Matches s (view c) →
        ∃ steps, steps ≤ (cmd.emit.size+2)*13 ∧
          let out := run P ω c steps
          out.pc=pc+cmd.emit.size ∧ placed B R (top+13) (fun i => (out.mem i).toNat) top a ∧
          out.input=c.input ∧ out.output=c.output ∧
          (∀ i, Outside 64 i → (i<top ∨ top+13 ≤ i) → out.mem i=c.mem i) ∧
          (∀ i, i<steps → ¬ IsCompleted P (run P ω c i)) ∧
          ∀ i ≤ steps, (run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i)≤usedCells c+i := by sorry
end DynApproxIdx.Main
