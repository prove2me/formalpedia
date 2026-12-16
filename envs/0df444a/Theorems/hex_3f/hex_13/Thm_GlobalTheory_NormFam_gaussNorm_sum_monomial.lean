-- Prove2me | Theorems.hex_3f.hex_13.Thm_GlobalTheory_NormFam_gaussNorm_sum_monomial
-- name    : GlobalTheory.NormFam.gaussNorm_sum_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:32:49.755592+00:00
-- url     : https://prove2.me/theorems/3f13fdc7-a92f-59cd-83d6-8b609c72d211
-- title:
--   Norm Fam: gauss Norm sum monomial
-- statement:
--   The Norm Fam construction uses the gauss Norm sum monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L132-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHomogeneousInvariantsNorms.lean#L132-L169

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

theorem GlobalTheory.NormFam.gaussNorm_sum_monomial {J : Type} [Fintype J] (e : J → ℕ) (he : Function.Injective e)
    (c : J → C) :
    Polynomial.gaussNorm (NormedField.toAbsoluteValue C) 1
      (∑ j, Polynomial.monomial (e j) (c j)) = ⨆ j, ‖c j‖ := by sorry
