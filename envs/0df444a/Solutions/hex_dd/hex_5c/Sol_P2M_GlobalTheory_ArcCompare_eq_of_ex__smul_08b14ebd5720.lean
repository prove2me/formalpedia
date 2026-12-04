-- Prove2me | solution 1 for P2M_GlobalTheory_ArcCompare_eq_of_ex__smul_08b14ebd5720
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:09.676665+00:00
-- url     : https://prove2.me/submissions/14ad3f75-1445-4e5d-99cb-9317501f6ee1

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicArcAgreesAnalyticDictionary
import Theorems.hex_df.hex_fb.Thm_GlobalTheory_eq_zero_of_forall_smul_mem_countable
import Theorems.hex_d7.hex_87.Thm_P2M_GlobalTheory_GtDict_ex__eq_iff_40bae620818f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcCompare
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
namespace GlobalTheory.ArcCompare
theorem _root_.solution {v v' : d.A.V} (h : ∀ s : ℂ, d.ex₀ (s • v) = d.ex₀ (s • v')) : v = v' := by
  have : Countable d.A.La := Finsupp.Countable.of_moduleFinite (R := ℤ)
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_smul_mem_countable (Set.countable_range d.A.P0) fun s => ?_
  obtain ⟨la, -, e⟩ := (d.ex₀_eq_iff _ _).1 (h s)
  exact ⟨la, by rw [← e, smul_sub]⟩
end GlobalTheory.ArcCompare
