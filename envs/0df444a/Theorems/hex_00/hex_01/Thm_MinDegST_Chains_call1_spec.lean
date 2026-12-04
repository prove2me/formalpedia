-- Prove2me | Theorems.hex_00.hex_01.Thm_MinDegST_Chains_call1_spec
-- name    : MinDegST.Chains.call1_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:08.930014+00:00
-- url     : https://prove2.me/theorems/00019bd0-ad92-53d5-9ad8-788d22990976
-- title:
--   Specification of the first subroutine call of the driver
-- statement:
--   The first call step of the driver writes the input $(n,k,\theta,$ number of forest edges, forest edges$)$ into a fresh block and runs the first subroutine. If that call meets its assumed specification, it leaves a good output in the block within the stated step bound and changes nothing else outside its scratch registers.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc MinDegST.L161 Function

theorem call1_spec {C : Consts} {V n k B : ℕ}
    {m a θ V1 V2 b1 b2 H : ℕ} {σ : Regs} {Bd len : ℕ} {Good : List ℤ → Prop}
    (h : DReg n m k a B σ) (hs : DSize V1 V2 b1 b2 H σ) (hθ : σ 125 = (θ : ℤ))
    {fsp : List ℕ} (hfs : Seg σ (B + 3 + 2 * m + 2) fsp) (hfl : fsp.length = 2 * a)
    (s : CallSpec C.c3 len V1 (C.N1 * (n + 1)) ([n, k, θ, a] ++ fsp) Bd Good)
    (hz : ∀ y, b1 ≤ y → σ y = 0) (hB : 200 ≤ B) (hb1 : B + 3 + 2 * m + 2 + 2 * a < b1)
    (hV : 2 * b1 + V1 * V1 + 2 * V1 + 2 + C.N1 * (n + 1) + C.N1 + n + k + θ + 10 * a + 20 ≤ V) :
    Runs V (call1S C) σ (fun t σ' =>
      t ≤ (4 * len + 48) * (Bd + 1) + 5 + (14 * a + 40) ∧
      (∀ y, (y < 100 ∨ 116 ≤ y) → (y < 133 ∨ 143 ≤ y) → (y < b1 ∨ b1 + V1 < y) → σ' y = σ y) ∧
      ∃ out : List ℤ, Good out ∧ ∀ l : List ℕ, out = Z l → l ≠ [] →
        σ' b1 = (l.length : ℤ) ∧ Seg σ' (b1 + 1) l ∧ l.length ≤ V1 ∧ (∀ x ∈ l, x ≤ V1)) := by sorry

end MinDegST.Chains
