-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_proof_1c6e2e073c3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:44:06.190146+00:00
-- url     : https://prove2.me/submissions/5d1de180-1ba3-4690-bc1f-f489bb65dc8e

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
import Theorems.hex_4f.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_chi_coord_cdbf7d402b46
import Theorems.hex_a3.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_bounds_04a07dc5aa0b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace MonomialDegree
theorem _root_.solution : MonomialDegree.Statement :=
  ⟨fun _ _ _ _ _ hx n => MonomialDegree.chi_coord hx n, MonomialDegree.bounds⟩
end MonomialDegree
end GroundTheory.Heights₂.Heights.HilbertSamuel
