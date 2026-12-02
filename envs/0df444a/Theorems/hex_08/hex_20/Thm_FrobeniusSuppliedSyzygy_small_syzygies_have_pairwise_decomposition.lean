-- Prove2me | Theorems.hex_08.hex_20.Thm_FrobeniusSuppliedSyzygy_small_syzygies_have_pairwise_decomposition
-- name    : FrobeniusSuppliedSyzygy.small_syzygies_have_pairwise_decomposition
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T13:30:24.512776+00:00
-- url     : https://prove2.me/theorems/08202235-1b41-5371-85fd-72d1cd638dea
-- title:
--   Small Boolean syzygies admit small pairwise decompositions
-- statement:
--   Over F₂, let Bᵢ = xᵢ²+xᵢ and let s₁,…,sₙ be outputs of one finite shared acyclic arithmetic DAG with S nodes. If every output has semantic total degree at most T and the formal polynomial identity Σᵢ Bᵢsᵢ=0 holds, define for i<j Kᵢⱼ=sᵢsⱼ+BᵢΔⱼsᵢ+Δᵢsⱼ, set Kⱼᵢ=Kᵢⱼ, and Kᵢᵢ=0. Here Δᵢ is the ordered linear Frobenius divided difference (Tᵢh+Tᵢ₋₁h)/Bᵢ: the variables before i are squared, and an i-exponent e>0 contributes the range e−1 through 2e−2. The open claim asserts that sᵢ=ΣⱼBⱼKᵢⱼ formally for every i, K is symmetric with zero diagonal, each entry has total degree at most 2T, and a shared DAG outputs K with at most S+C·(n(S+1)+n²) nodes for one uniform constant C, apart from wiring/index bit costs. This is a promise/existence statement, not an algorithm testing whether the input is a syzygy; it does not prove the original P06 problem or assert originality.
-- source:
--   Research candidate NOTE:035 §1, using NOTE:025 §§1,3; fixed source commit 0b6adbc100ab80cf4864cc41ce8e1e649a3e5a2c.

import Definitions.hex_b2.hex_7a.Def_Def_FrobeniusSuppliedSyzygy

theorem FrobeniusSuppliedSyzygy.small_syzygies_have_pairwise_decomposition : FrobeniusSuppliedSyzygy.SyzygyExtractionStatement := by sorry
