-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.Coef.prod_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:34:09.877176+00:00
-- url     : https://prove2.me/submissions/b65d8116-0666-4e68-b81b-fabffea183b4

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsAppTopOfSection
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_da.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmSpMapUnitOn
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishTorsion
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIsoRel
import Definitions.hex_fd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionNe
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Coef
open GlobalTheory.UT GlobalTheory.UT.SymFrame ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.Poinc.Sep.Coef
theorem _root_.solution {K : Type} [Field K] {k₀ : Subfield K} {z : Sp K} {I : Type} (S : Finset I)
    {s : I → ((Sp K).presheaf.stalk z)ˣ} (h : ∀ i, ∃ c ∈ k₀, (s i).val = toStk z c) :
    ∃ c ∈ k₀, (∏ i ∈ S, s i).val = toStk z c := by
  choose c hc e using h
  exact ⟨∏ i ∈ S, c i, k₀.prod_mem fun i _ => hc i, by rw [Units.coe_prod, map_prod]; exact Finset.prod_congr rfl fun i _ => e i⟩
end GlobalTheory.Poinc.Sep.Coef
