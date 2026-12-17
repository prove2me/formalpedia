-- Prove2me | solution 1 for GlobalTheory.ThetaLevel.torsVals_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:10:40.891582+00:00
-- url     : https://prove2.me/submissions/7edf8a14-45ec-4921-846f-0216696dac55

import Mathlib
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsValsReal
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.SiegelTor GlobalTheory.UT
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaLevel
namespace GlobalTheory.ThetaLevel
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} (ρ : S.Real) :
    TorsVals ρ.P ρ.rig (baseOver (Sp S.R)) ρ.th₁ (S.r * S.N) (fun a => fn (⟨S.th a, S.th_mem a⟩ : S.R)) := by
  refine ⟨ρ.pt, ρ.fr, ρ.fr_tors, ρ.th_val, fun K _ _ x z hz => ?_⟩
  obtain ⟨a, ha, -⟩ := ρ.pt_bij K (x ≫ (baseOver (Sp S.R)).hom) z hz
  refine ⟨a, ?_⟩
  rw [← ha]
  exact congrArg (· ≫ (ρ.pt a).left) (Category.comp_id x)
end GlobalTheory.ThetaLevel
