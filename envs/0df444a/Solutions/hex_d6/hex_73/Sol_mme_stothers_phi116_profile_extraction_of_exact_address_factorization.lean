-- Prove2me | solution 1 for mme_stothers_phi116_profile_extraction_of_exact_address_factorization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-09-02T20:54:20.059978+00:00
-- url     : https://prove2.me/submissions/7dc1d4c0-c4a9-46e9-b3c6-d5db49b6c3fd

import Theorems.hex_74.hex_8e.Thm_mme_stothers_phi116_exact_address_cyclic_value_below
import Theorems.hex_3f.hex_0a.Thm_mme_stothers_phi116_outer_hashing_from_address_cyclic_values

open MME BigOperators

universe u

set_option autoImplicit false
set_option warningAsError true

theorem solution
    {K : Type u} [Field K] (tau a : Real)
    (htauLower : 2 ≤ 3 * tau) (htauUpper : 3 * tau ≤ 3)
    (haPos : 0 < a) (haLt : a < 1)
    (hfactor :
      ∀ {N alpha beta : ℕ}, alpha + beta = N →
        ∀ address : CWQ6ExactCoupledAddress N alpha beta,
          TensorObj.Restrict
            (TensorObj.kronFin 4 (fun r ↦
              (MME.StothersFourth.Phi116.phi116ComponentObj K r).kronPow
                (MME.StothersFourth.Phi116.phi116ComponentMultiplicity
                  alpha beta r)))
            (gradedAddressBlock
              (MME.StothersFourth.Phi116.cwPhi116ThreeGrading K)
              address.1)) :
    ∀ V : Real, 0 ≤ V →
      V < 4 *
        (((2 * MME.StothersFourth.L 6 tau) / a) ^ a *
          ((MME.StothersFourth.E 6 tau ^ (2 : ℕ)) / (1 - a)) ^
            (1 - a)) →
      HasTauValueAtLeast
        (cyclicSymmetrization
          (MME.StothersFourth.cwFourthConstituent K 6 1 1 6)) tau V := by
  apply mme_stothers_phi116_outer_hashing_from_address_cyclic_values
    tau a htauLower htauUpper haPos haLt
  intro N alpha beta hsum address W hWpos hWcoupled hWrect
  exact mme_stothers_phi116_exact_address_cyclic_value_below
    tau htauLower address (hfactor hsum address) W hWpos hWcoupled hWrect
