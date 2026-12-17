-- Prove2me | Theorems.hex_2b.hex_75.Thm_Sublemma_MO_mo_405665
-- name    : Sublemma.MO.mo_405665
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:59.951647+00:00
-- url     : https://prove2.me/theorems/2b756f99-64e2-5d40-b37d-c22f801dcc2b
-- title:
--   Künneth isomorphism for the internal Hom of complexes
-- statement:
--   # Künneth isomorphism for the internal Hom of complexes
--
--   Source: https://mathoverflow.net/questions/405665
--
--   For complexes X and Y over a field, the question asks whether degree n
--   cohomology of their internal Hom is isomorphic to the product of the
--   linear map spaces from Hⁱ(X) to Hⁱ⁺ⁿ(Y).
--
--   ## Formalization notes
--
--   The source uses cohomological grading and the full product over integral
--   degrees. The factor indexed by i corresponds to the pair (i, i + n).
--   The internal Hom uses Mathlib's cochains and signed differential, retaining
--   the field action by bundling each degree as a module over that field.
--   Both complexes are arbitrary, with no boundedness or dimension assumptions.
-- source:
--   https://mathoverflow.net/questions/405665

import Mathlib
import Definitions.hex_7d.hex_48.Def_Sublemma_Rem_mo_405665

set_option autoImplicit false

open Problem
open CategoryTheory CochainComplex.HomComplex
universe u

namespace Sublemma.MO
theorem mo_405665 : ∀ (k : Type u) [Field k] (X Y : CochainComplex (ModuleCat.{u} k) ℤ)
    (n : ℤ),
    Nonempty (((linearHomComplex X Y).homology n) ≃ₗ[k]
      (∀ i : ℤ, (X.homology i) →ₗ[k] (Y.homology (i + n)))) := by sorry
end Sublemma.MO
