-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.sect_eq_of_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:40.238129+00:00
-- url     : https://prove2.me/submissions/db9fcbaf-5785-4316-be0b-ac2fe33e9430

import Definitions.hex_77.hex_cb.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfGen
import Definitions.hex_10.hex_01.Def_Development_EtaleCohomology_EtaleTrace_ChartOverKPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (s t : Γ(X, U))
    (h : ∀ (y : X) (hy : y ∈ U), algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy s) =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy t)) : s = t := by
  apply TopCat.Presheaf.section_ext X.sheaf
  intro y hy
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  have hst : s = t := by
    apply Scheme.germToFunctionField_injective X U
    have := h y hy
    rwa [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField] at this
  rw [hst]
end LateralTheory.EtaleTrace.Cov
