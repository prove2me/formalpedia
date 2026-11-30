-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.cast_simplex_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:50:47.164951+00:00
-- url     : https://prove2.me/submissions/5310f346-c538-473d-9d44-cea59f8b6602

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation

set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution {a b : ℕ} (h : a = b) (s : Simplex p a) (i : Fin (b + 1)) :
    (Equiv.cast (congrArg (Simplex p) h) s) i = s (Fin.cast (by rw [h]) i) := by
  cases h; rfl
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
