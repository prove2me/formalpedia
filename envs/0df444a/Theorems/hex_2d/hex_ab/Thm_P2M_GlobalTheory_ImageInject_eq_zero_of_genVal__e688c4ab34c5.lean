-- Prove2me | Theorems.hex_2d.hex_ab.Thm_P2M_GlobalTheory_ImageInject_eq_zero_of_genVal__e688c4ab34c5
-- name    : P2M_GlobalTheory_ImageInject_eq_zero_of_genVal__e688c4ab34c5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:26.077167+00:00
-- url     : https://prove2.me/theorems/2dab8d0a-b1b5-52b8-8481-28bb36c98246
-- title:
--   P2 M Global Theory Image Inject eq zero of gen Val  e688c4ab34c5: P2 M Global Theory Image Inject eq zero of gen Val  e688c4ab34c5
-- statement:
--   The P2 M Global Theory Image Inject eq zero of gen Val  e688c4ab34c5 construction uses the P2 M Global Theory Image Inject eq zero of gen Val  e688c4ab34c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSectionsHeightBound.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSectionsHeightBound.lean#L78-L84

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsChowFormIntLineZero
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSectionsGoodStatement
import Definitions.hex_bf.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSectionsGoodTwo
import Definitions.hex_67.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSectionsGoodThree
import Definitions.hex_de.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSectionsHeightBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ImageInject

theorem P2M_GlobalTheory_ImageInject_eq_zero_of_genVal__e688c4ab34c5 {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r}
    {Z : Comp Xo c} {G : WTZ E} {f : Rul Xo c} (hf : f ∈ cuspOn U Z G) (h0 : genVal Z f = 0) : f = 0 := by sorry

alias «GlobalTheory».«ImageInject».«eq_zero_of_genVal'» := P2M_GlobalTheory_ImageInject_eq_zero_of_genVal__e688c4ab34c5
