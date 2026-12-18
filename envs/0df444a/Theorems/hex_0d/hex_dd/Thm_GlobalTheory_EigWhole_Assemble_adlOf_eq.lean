-- Prove2me | Theorems.hex_0d.hex_dd.Thm_GlobalTheory_EigWhole_Assemble_adlOf_eq
-- name    : GlobalTheory.EigWhole.Assemble.adlOf_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:54:46.355033+00:00
-- url     : https://prove2.me/theorems/0ddd8f57-ee3d-5e31-b4fd-6f3e7ede8de8
-- title:
--   Assemble: adl Of eq
-- statement:
--   The Assemble construction uses the adl Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamModelOfHypotheses.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamModelOfHypotheses.lean#L51-L56

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_d7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicDivisorInducedNeg
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedMetricArithmeticFunctionShiftStatement
import Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFlagWholeSymbolMultiple
import Definitions.hex_e0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelOfHypotheses
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ConstLat GlobalTheory.ArInt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open GlobalTheory.ShFam.Pad.LieGen
open scoped Classical
open GlobalTheory GlobalTheory.EigWhole GlobalTheory.EigWhole.Assemble
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)

theorem GlobalTheory.EigWhole.Assemble.adlOf_eq {C : GlobalTheory.TrueGeo.CxSt F} (hm : Mets Y C) {w w' : Sym E →₀ ℤ} (h : expo Dw w' = expo Dw w)
    (h' : parOf w' = parOf w) : adlOf Y hm w' = { adlOf Y hm w with lg := (adlOf Y hm w').lg } := by sorry
