-- Prove2me | Theorems.hex_2e.hex_2a.Thm_NullConeFocusing_countable_vacua
-- name    : NullConeFocusing.countable_vacua
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:23:20.830785+00:00
-- url     : https://prove2.me/theorems/2e2a0a99-1186-5539-a3bd-666217cd2b5a
-- title:
--   Finite-support kernel witnesses in a fixed countable vacuum model
-- statement:
--   Let $(b_j)_{j\geq0}$ be the canonical Hilbert basis of $\ell^2(\mathbb N;\mathbb C)$, and let $L$ be any complex-linear map from this space to a finite-dimensional complex inner-product space. For some finite $F\subset\mathbb N$ and complex coefficients $z_j$,
--
--   $$
--   0\ne\sum_{j\in F}z_j b_j\in\ker L.
--   $$
--
--   The fixed countable model supplies an exactly invisible, finitely supported test for every finite-dimensional readout.
-- source:
--   Original Prove2Me finite-readout model motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (D.45), https://arxiv.org/html/2611.34924v1#A4.E45.

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped Topology

theorem NullConeFocusing.countable_vacua {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]  (L : lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] V) :
    let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) :=
      ⟨LinearIsometryEquiv.refl ℂ _⟩
    ∃ (F : Finset ℕ) (z : ℕ → ℂ), (∑ j ∈ F, z j • (b j)) ≠ 0 ∧
      L (∑ j ∈ F, z j • (b j)) = 0 := by sorry
