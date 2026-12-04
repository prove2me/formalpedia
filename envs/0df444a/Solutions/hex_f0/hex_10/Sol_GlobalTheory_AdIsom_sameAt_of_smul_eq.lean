-- Prove2me | solution 1 for GlobalTheory.AdIsom.sameAt_of_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:58.709714+00:00
-- url     : https://prove2.me/submissions/f9506bbd-b28e-4d40-8dc3-b316190f4ad5

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_93.hex_d4.Thm_GlobalTheory_AdIsom_inv_mulVec_smul
import Theorems.hex_46.hex_da.Thm_GlobalTheory_AdIsom_mem_hat_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
namespace GlobalTheory.AdIsom
theorem _root_.solution {Q : Pl D.host.E} {n : ℕ} {β β' : GL (Fin n) (EAf D)} (h : idem Q • β.val = idem Q • β'.val) :
    SameAt Q (lat β) (lat β') := fun y => by
  rw [mem_hat_lat, mem_hat_lat, inv_mulVec_smul h]
end GlobalTheory.AdIsom
