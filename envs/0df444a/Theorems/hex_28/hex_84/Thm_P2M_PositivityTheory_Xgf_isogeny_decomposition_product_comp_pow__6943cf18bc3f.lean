-- Prove2me | Theorems.hex_28.hex_84.Thm_P2M_PositivityTheory_Xgf_isogeny_decomposition_product_comp_pow__6943cf18bc3f
-- name    : P2M_PositivityTheory_Xgf_isogeny_decomposition_product_comp_pow__6943cf18bc3f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:47:41.165135+00:00
-- url     : https://prove2.me/theorems/28844621-c876-5c6a-865f-d3d78e6d063b
-- title:
--   P2 M Positivity Theory Xgf isogeny decomposition product comp pow  6943cf18bc3f: P2 M Positivity Theory Xgf isogeny decomposition product comp pow  6943cf18bc3f
-- statement:
--   The P2 M Positivity Theory Xgf isogeny decomposition product comp pow  6943cf18bc3f construction uses the P2 M Positivity Theory Xgf isogeny decomposition product comp pow  6943cf18bc3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieIntA.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieIntA.lean#L27-L29

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_81.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMapStatement
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_20.hex_6a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.isogeny_decomposition_product
variable {S : Scheme.{0}} {R : Type} [CommRing R]

theorem P2M_PositivityTheory_Xgf_isogeny_decomposition_product_comp_pow__6943cf18bc3f {X A : Over S} [GrpObj A] (x : X ⟶ A) (g : A ⟶ A) : ∀ N : ℕ, x ≫ g ^ N = (x ≫ g) ^ N
  := by sorry

alias «PositivityTheory».«Xgf».«isogeny_decomposition_product».«comp_pow'» := P2M_PositivityTheory_Xgf_isogeny_decomposition_product_comp_pow__6943cf18bc3f
