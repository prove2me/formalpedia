-- Prove2me | solution 1 for Formalism.L2.Th1.F2.density_integrable_fundDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:04:29.377394+00:00
-- url     : https://prove2.me/submissions/5d2ec00e-27c3-45f7-95bc-7bfe35a43a94

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_cc.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_DensityIntegrableFundDomain
import Theorems.hex_06.hex_a4.Thm_Formalism_L2_Th1_F2_dens_continuous
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Pointwise
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
namespace Formalism.L2.Th1.F2
theorem _root_.solution (L : PeriodPair) (G : ℂ → ℂ) (hG : Continuous G) :
    IntegrableOn (dens L.lattice.toAddSubgroup G) (ZSpan.fundamentalDomain L.basis) volume := by
  have hb := ZSpan.fundamentalDomain_isBounded L.basis
  exact ((dens_continuous _ G hG).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
end Formalism.L2.Th1.F2
