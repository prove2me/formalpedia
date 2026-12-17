-- Prove2me | solution 1 for Young.Hybrid.pull2
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:37.716935+00:00
-- url     : https://prove2.me/submissions/e50bf4cb-2e6f-4eda-a7e1-523bbaa0aa72

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_76.hex_73.Def_Young_Hybrid_Glue411
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# One outer tuple of Lemma 4.11 (Theorem 1.5, stage E2)

After `sum_pairs_lemma411`, an outer tuple contributes
`Σ_x Σ_{χ₁', ζ₁, χ₂', ζ₂} Σ_{r'} pairAvg_R(ν ↦ Σ_{k'} pairAvg_k(θ ↦ F))`.
`config_bound`: if every twisted bilinear form of the configuration `(r', k', γ, γ_k)` is bounded by
`B(r', k')` times the side norms, the contribution of the outer tuple is at most
`Σ_{r', k'} τ(r') τ(k') B(r', k') (Σ_{ν, θ} N₁)^{1/2} (Σ_{ν, θ} N₂)^{1/2}`.
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

section linear

variable {R : ℕ} [NeZero R]

















end linear



section pairs

variable {k : ℕ}



















end pairs

end Young.Hybrid



open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {k : ℕ}

theorem solution {M δ ρ κ : Type*} [AddCommMonoid M] (D : Finset δ) (Rs : Finset ρ) (Ks : Finset κ)
    (f : δ → ρ → κ → M) :
    ∑ d ∈ D, ∑ r ∈ Rs, ∑ k ∈ Ks, f d r k = ∑ r ∈ Rs, ∑ k ∈ Ks, ∑ d ∈ D, f d r k :=
  sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)
