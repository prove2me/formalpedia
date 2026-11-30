-- Prove2me | solution 1 for DeciSigma1.Holes.Fresh.retained_of_mem_sites
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:04:01.793682+00:00
-- url     : https://prove2.me/submissions/a39afea2-511b-4371-8801-345732e22802

module
public import Definitions.hex_01.hex_65.Def_LeanPool_DeciSigma1_Holes_Fresh_Deletion
public import Definitions.hex_02.hex_4e.Def_LeanPool_DeciSigma1_Holes_Fresh_DeletionCoordinates
public import Theorems.hex_63.hex_9e.Thm_DeciSigma1_Holes_Fresh_StrictlySeparated_lt

set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers DeciSigma1.Words
open Finset
variable {δ : ℕ} {cs : Finset ℕ}
namespace DeciSigma1.Holes.Fresh
theorem _root_.solution (hs : StrictlySeparated δ cs) {c : ℕ} (hc : c ∈ cs) :
    Retained δ cs c := by
  intro c' hc' ⟨h1, h2⟩
  have := hs.lt hc' hc h1
  omega
end DeciSigma1.Holes.Fresh
