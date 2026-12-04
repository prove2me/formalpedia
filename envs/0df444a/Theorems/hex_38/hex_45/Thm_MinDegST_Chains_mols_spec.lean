-- Prove2me | Theorems.hex_38.hex_45.Thm_MinDegST_Chains_mols_spec
-- name    : MinDegST.Chains.mols_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:08.991886+00:00
-- url     : https://prove2.me/theorems/3845821e-0aa3-5565-ad16-794a885cf899
-- title:
--   Parsing the molecule list
-- statement:
--   `mols` reads the list of molecules and writes the source parent codes, the entry flags of the regions and the initial queue of the forest search, within $30\cdot$(number of molecules)$+10$ steps.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc Function

theorem mols_spec {V n H ma : ℕ} {σ : Regs} {ms : List (ℕ × ℕ × ℕ)} {reg : ℕ → ℕ}
    (h10 : σ 10 = ((1 : ℕ) : ℤ)) (h11 : σ 11 = ((0 : ℕ) : ℤ)) (h12 : σ 12 = ((2 : ℕ) : ℤ))
    (h21 : σ 21 = ((H + n : ℕ) : ℤ)) (h22 : σ 22 = ((H + 2 * n : ℕ) : ℤ))
    (h23 : σ 23 = ((H + 3 * n : ℕ) : ℤ)) (h24 : σ 24 = ((H + 4 * n : ℕ) : ℤ))
    (h35 : σ 35 = (ma : ℤ)) (hmol : Seg σ ma (ms.length :: triples ms))
    (hlt : ∀ m ∈ ms, m.2.1 < n ∧ m.2.2 < n) (hnd : (ms.map fun m => m.2.1).Nodup)
    (hlen : ms.length ≤ n)
    (hreg : Arr σ (H + n) n reg) (hregle : ∀ v, reg v ≤ n)
    (hz1 : Arr σ (H + 2 * n) n (fun _ => 0)) (hz2 : Arr σ (H + 4 * n) n (fun _ => 0))
    (hH : 100 ≤ H) (hmaH : ma + 3 * ms.length + 1 ≤ H) (hma : 100 ≤ ma)
    (hV : H + 6 * n + 10 ≤ V) :
    Runs V mols σ (fun t σ' => t ≤ 30 * ms.length + 10 ∧
      (∃ pc ent, MInv n H ms reg σ ms.length pc ent σ')) := by sorry

end MinDegST.Chains
