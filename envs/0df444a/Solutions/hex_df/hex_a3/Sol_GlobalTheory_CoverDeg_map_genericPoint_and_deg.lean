-- Prove2me | solution 1 for GlobalTheory.CoverDeg.map_genericPoint_and_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:43.051303+00:00
-- url     : https://prove2.me/submissions/97bfdd06-47ae-40b0-acf8-4e53a6dee9bb

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegree
import Theorems.hex_82.hex_7b.Thm_GlobalTheory_CoverDeg_j_genericPoint
import Theorems.hex_a4.hex_95.Thm_GlobalTheory_CoverDeg_j_residueDegree
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_43.hex_58.Thm_GlobalTheory_CurveDegreesCompare_residueDegree_comp
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.CoverDeg
namespace GlobalTheory.CoverDeg
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y)
    (V' : Cover Y) (b : V'.X ⟶ V.X) (hb : b ≫ V.p = V'.p) (g : V'.G ⟶ V.G),
    V'.j ≫ b = g ≫ V.j → g ≫ V.π = V'.π → g (genericPoint V'.G) = genericPoint V.G →
    b (genericPoint V'.X) = genericPoint V.X ∧ b.residueDegree (genericPoint V'.X) * V.deg = V'.deg := by
  intro F _ _ Y V V' b _ g hjb hπ hg
  have hpt : b (genericPoint V'.X) = genericPoint V.X := by
    rw [← j_genericPoint V', ← Scheme.Hom.comp_apply, hjb, Scheme.Hom.comp_apply, hg, j_genericPoint V]
  refine ⟨hpt, ?_⟩
  have h1 := CurveDegreesCompare.residueDegree_comp V'.j b (genericPoint V'.G)
  have h2 := CurveDegreesCompare.residueDegree_comp g V.j (genericPoint V'.G)
  have h3 := CurveDegreesCompare.residueDegree_comp g V.π (genericPoint V'.G)
  rw [hjb, h2] at h1
  rw [j_residueDegree, j_residueDegree, mul_one, one_mul, j_genericPoint V'] at h1
  unfold Cover.deg
  rw [← hπ, h3, hg, h1, mul_comm]
end GlobalTheory.CoverDeg
