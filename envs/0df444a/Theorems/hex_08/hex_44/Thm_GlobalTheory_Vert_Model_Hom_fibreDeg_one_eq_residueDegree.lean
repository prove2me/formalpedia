-- Prove2me | Theorems.hex_08.hex_44.Thm_GlobalTheory_Vert_Model_Hom_fibreDeg_one_eq_residueDegree
-- name    : GlobalTheory.Vert.Model.Hom.fibreDeg_one_eq_residueDegree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:35:19.60187+00:00
-- url     : https://prove2.me/theorems/08441160-4879-50b9-af9b-d99ec82a7e3a
-- title:
--   Hom: fibre Deg one eq residue Degree
-- statement:
--   The Hom construction uses the fibre Deg one eq residue Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreDegreeMultiplicative.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreDegreeMultiplicative.lean#L139-L142

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_3d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreDegreeMultiplicative
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.Hom
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.Vert.Model.Hom.fibreDeg_one_eq_residueDegree {Z₁ Z : Model O} (f : Hom Z₁ Z) (hf : f.relDim = 0) :
    f.fibreDeg 1 = (f.f.residueDegree (genericPoint Z₁.X) : ℚ) := by sorry
