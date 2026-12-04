-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabCoverPf.slab_covering_of_strong_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:44:41.704906+00:00
-- url     : https://prove2.me/submissions/ebf2b57c-5181-4903-bbe8-398c55bb407e

import Definitions.hex_b6.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfSteps
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_1a.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfLam
import Definitions.hex_f3.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPf
import Theorems.hex_b6.hex_ff.Thm_Formalism_L2_SG_Pf_SlabCoverPf_slabCoverC_of
import Theorems.hex_fa.hex_01.Thm_Formalism_L2_SG_Pf_SlabCoverPf_finite_infinite_injective
import Theorems.hex_71.hex_7f.Thm_Formalism_L2_SG_Pf_SlabCoverPf_nLift_of
import Theorems.hex_2b.hex_4d.Thm_Formalism_L2_SG_Pf_SlabCoverPf_nStrongApprox_of
import Theorems.hex_61.hex_8c.Thm_Formalism_L2_SG_Pf_SlabCoverPf_nilradical_rational_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.KExpCut
  Formalism.L2.SG.Full Formalism.L2.SG.Pf.Slab
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabCoverPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.SlabCoverPf
theorem _root_.solution (hD : NDense) (hNC : Formalism.L2.SG.TermOp.Vanish.NilradicalConjLevel) (hRL : RatLeviC) (hPD : PsiDdC) :
    SlabCoverC :=
  slabCoverC_of finite_infinite_injective (nStrongApprox_of hD) (nLift_of hNC) nilradical_rational_lattice hRL hPD
end Formalism.L2.SG.Pf.SlabCoverPf
