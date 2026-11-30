-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotU.isOpen_conjSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:10:54.143278+00:00
-- url     : https://prove2.me/submissions/be044dcf-dcd7-44a0-a5a3-a76204c8b11d

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_d1.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableT2LocalField
import Definitions.hex_e5.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeSupport
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotU
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.CompanionTheory.QuotU
theorem _root_.solution {H U : Subgroup G} (hU : IsOpen (U : Set G)) (r : G) :
    IsOpen (conjSet H U r) :=
  hU.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
end GlobalTheory.CompanionTheory.QuotU
