-- Prove2me | solution 1 for UpperTheory.V.Two.XRk.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:39:38.951478+00:00
-- url     : https://prove2.me/submissions/206603d2-8af3-4c53-be61-a4012f7916ca

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Theorems.hex_07.hex_3c.Thm_UpperTheory_V_Two_CardLe_mono
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono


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
namespace XRk
theorem _root_.solution {l N : ℕ} {U : Subgroup (G F Ω)} {r r' : ℕ} (hl : 0 < l) (h : XRk l N U r) (hr : r ≤ r') : XRk l N U r' :=
  CardLe.mono h (Nat.pow_le_pow_right hl hr)
end XRk
end UpperTheory.V.Two
