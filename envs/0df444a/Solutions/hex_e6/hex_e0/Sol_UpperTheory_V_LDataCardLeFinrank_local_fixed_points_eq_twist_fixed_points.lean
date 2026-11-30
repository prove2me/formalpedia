-- Prove2me | solution 1 for UpperTheory.V.LDataCardLeFinrank.local_fixed_points_eq_twist_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:41:10.896816+00:00
-- url     : https://prove2.me/submissions/a97a965d-a2a5-430e-8aa8-2d46ff645393

import Mathlib
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_b1.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalOpen
import Definitions.hex_ed.hex_52.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFinite
import Definitions.hex_32.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ContScal
import Definitions.hex_d3.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_H0ScalRepInvPowEqTwistInv
import Definitions.hex_b2.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LenTwist
import Definitions.hex_1d.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_Ranges
import Definitions.hex_0d.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_IneOpen
import Definitions.hex_14.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_NonemptyH0GlobalEquivGaloisImage
import Theorems.hex_7e.hex_a5.Thm_UpperTheory_V_LDataCardLeFinrank_H0_scalRep_inv_pow_eq_twistInv
import Theorems.hex_59.hex_34.Thm_UpperTheory_V_LDataCardLeFinrank_ranges


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.LDataCardLeFinrank
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]
namespace UpperTheory.V.LDataCardLeFinrank
theorem _root_.solution (D : LData F Ω l) (e : ℤ) (v : D.S) :
    H0 ((qzTw D e).comp (locFam D.S D.A v)) = KStar.TotallyRealRoots.twistInv l (QZ l) (decImage F l (D.A v)) e.natAbs := by
  show H0 (scalRep (QZ l) ((D.chi.comp (locFam D.S D.A v)) ^ (-e))) = _
  rw [H0_scalRep_inv_pow_eq_twistInv, (ranges F Ω l D).2.2 v]
end UpperTheory.V.LDataCardLeFinrank
