-- Prove2me | Theorems.hex_04.hex_7c.Thm_GlobalTheory_NormFam_gaussNorm_prod
-- name    : GlobalTheory.NormFam.gaussNorm_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:25:54.432156+00:00
-- url     : https://prove2.me/theorems/047c899e-9cc9-535b-ac36-01c5cacf663c
-- title:
--   Norm Fam: gauss Norm prod
-- statement:
--   The Norm Fam construction uses the gauss Norm prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L102-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L102-L114

import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NormFam
variable {C : Type} [NormedField C]

theorem GlobalTheory.NormFam.gaussNorm_prod [IsUltrametricDist C] {κ : Type} (s : Finset κ) (p : κ → Polynomial C) :
    Polynomial.gaussNorm (NormedField.toAbsoluteValue C) 1 (∏ i ∈ s, p i) =
      ∏ i ∈ s, Polynomial.gaussNorm (NormedField.toAbsoluteValue C) 1 (p i) := by sorry
