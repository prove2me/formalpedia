-- Prove2me | solution 1 for GlobalTheory.FlagZ.IsHh.eq_hh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:30:02.683551+00:00
-- url     : https://prove2.me/submissions/3388e8b2-feda-4718-a2fe-66ab9aef6618

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Theorems.hex_74.hex_44.Thm_GlobalTheory_FlagZ_isArithVar_of_dim
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_FlagZ_isHh_hh
import Theorems.hex_4f.hex_25.Thm_GlobalTheory_ArInt_Model_isArFun_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
open GlobalTheory GlobalTheory.FlagZ
open GlobalTheory.FlagPoly GlobalTheory.ArInt Formalism.DegreeFormula
variable (ι : Type) [Fintype ι] (N : ℕ)
variable {ι N}
variable (ι N)
variable {ι N}
namespace GlobalTheory.FlagZ
namespace IsHh
theorem _root_.solution {E : ℕ} (hd : topologicalKrullDim (Fl ι N) = (E + 1 : ℕ)) {Φ : Pol ι N →ₗ[ℝ] ℝ}
    (hΦ : IsHh ι N Φ) : Φ = hh ⟨Φ, hΦ⟩ :=
  Model.isArFun_unique (isArithVar_of_dim _ _ hd) hΦ (isHh_hh _)
end IsHh
end GlobalTheory.FlagZ
