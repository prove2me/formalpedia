-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeRes.exists_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:56:06.500346+00:00
-- url     : https://prove2.me/submissions/6506d73d-7447-44f4-bee4-f915183913cb

import Mathlib
import Definitions.hex_6e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentPartialDerivationUnique
import Theorems.hex_06.hex_36.Thm_GlobalTheory_CompanionTheory_ConeRes_res_single
import Theorems.hex_ec.hex_4b.Thm_GlobalTheory_CompanionTheory_ConeRes_res_derivation_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeRes
open AddMonoidAlgebra
variable {K : Type} [Field K] {d : ℕ}
namespace GlobalTheory.CompanionTheory.ConeRes
theorem _root_.solution (K : Type) [Field K] (d : ℕ) :
    ∃ res : AddMonoidAlgebra K (Fin d →₀ ℤ) →ₗ[K] K,
      (∀ (m : Fin d →₀ ℤ) (c : K), res (AddMonoidAlgebra.single m c) =
        if m = -(∑ j : Fin d, Finsupp.single j 1) then c else 0) ∧
      ∀ (k : Fin d) (D : Derivation K (AddMonoidAlgebra K (Fin d →₀ ℤ))
          (AddMonoidAlgebra K (Fin d →₀ ℤ))),
        (∀ j : Fin d, D (AddMonoidAlgebra.single (Finsupp.single j 1) 1) =
          if j = k then 1 else 0) →
        ∀ a : AddMonoidAlgebra K (Fin d →₀ ℤ), res (D a) = 0 :=
  ⟨res K d, res_single, fun k D hD a => res_derivation_eq_zero k D hD a⟩
end GlobalTheory.CompanionTheory.ConeRes
