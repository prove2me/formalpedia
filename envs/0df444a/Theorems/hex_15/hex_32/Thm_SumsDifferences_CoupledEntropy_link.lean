-- Prove2me | Theorems.hex_15.hex_32.Thm_SumsDifferences_CoupledEntropy_link
-- name    : SumsDifferences.CoupledEntropy.link
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:06:58.417454+00:00
-- url     : https://prove2.me/theorems/153227d2-4061-5bf3-8f25-09935532e5f9
-- title:
--   Coupled Entropy: link
-- statement:
--   The coupled Ruzsa triangle inequality on the grid (Lemma 3.2):
--   `L + h(i, j) ≤ h(i + 1, j) + h(i, j + 1)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CoupledEntropyCore.lean#L88-L98
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CoupledEntropyCore.lean#L88-L98

module
public import Mathlib
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledEntropy.link {Γ : Finset (G × G)} (hΓ : Γ.Nonempty)
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q') (i j : ℕ) :
    Real.log #Γ + ent (P (margFst Γ) (margSnd Γ) i j)
      ≤ ent (P (margFst Γ) (margSnd Γ) (i + 1) j)
        + ent (P (margFst Γ) (margSnd Γ) i (j + 1)) := by sorry
