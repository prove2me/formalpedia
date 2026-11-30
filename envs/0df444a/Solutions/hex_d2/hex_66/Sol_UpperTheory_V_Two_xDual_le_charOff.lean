-- Prove2me | solution 1 for UpperTheory.V.Two.xDual_le_charOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:46:22.132792+00:00
-- url     : https://prove2.me/submissions/f0998ef5-cc9d-4c31-b719-f15260e647a9

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open scoped Pointwise
open UpperTheory UpperTheory.V
open UpperTheory.V.Two
variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable {F Ω}
namespace UpperTheory.V.Two
theorem _root_.solution (N N' : ℕ) (U : Subgroup (G F Ω)) (l : ℕ) :
    XDual N U (ZMod l) (ZMod l) ≤ CharOff U (ineOff F Ω N') l := by
  rintro φ ⟨h1, h2, h3, -⟩
  refine ⟨h1, h2, ?_⟩
  rintro u ⟨A, -, hA⟩
  exact h3 A u hA
end UpperTheory.V.Two
