-- Prove2me | solution 1 for GlobalTheory.UPoinc.ShortBound.one_le_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T02:50:09.995416+00:00
-- url     : https://prove2.me/submissions/ffe5540d-c77d-46e8-a338-a35a6a4c6548

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_4d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemHasTestsOfRealPoint
import Definitions.hex_ca.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableReductionPpavPadicField
import Definitions.hex_68.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationExistenceAndTorsionStatements
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_8f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemMaximalIdealExpLeNormVal
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTrait
import Definitions.hex_a6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsUnitaryClassicalTraitStatement
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassicalTraitPeriodsBoundedBelow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_2b.hex_18.Thm_GlobalTheory_CharRank_finrank_le_min
import Theorems.hex_75.hex_95.Thm_GlobalTheory_Forms_projective_of_int
import Theorems.hex_59.hex_86.Thm_GlobalTheory_UPoinc_UTrait_finrank_le_min
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ShortBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.UPoinc.ShortBound
theorem _root_.solution (T : UTrait Xo c) {x : T.P.D.toPre.X} (hx : x ≠ 0) : 1 ≤ Dw.p + Dw.q := by
  haveI : Module.Projective (𝓞 E) T.P.D.toPre.X := GlobalTheory.Forms.projective_of_int (𝓞 E) _
  haveI : Module.Finite (𝓞 E) T.P.D.toPre.X := Module.Finite.of_restrictScalars_finite ℤ _ _
  haveI : Nontrivial T.P.D.toPre.X := ⟨x, 0, hx⟩
  have h1 : 0 < Module.finrank (𝓞 E) T.P.D.toPre.X := Module.finrank_pos
  have h2 := UTrait.finrank_le_min E H Dw l Xo c T
  omega
end GlobalTheory.UPoinc.ShortBound
