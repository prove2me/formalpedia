-- Prove2me | solution 1 for GlobalTheory.AdIsom.isBasisAt_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:16:32.798487+00:00
-- url     : https://prove2.me/submissions/68ddd775-34e1-40b5-aaea-8630845453e1

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGLOfIsVecBasisAt
import Theorems.hex_cc.hex_87.Thm_GlobalTheory_AdIsom_basis_gen
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_cf.hex_7d.Thm_GlobalTheory_AdIsom_idem_mem
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_9a.hex_30.Thm_GlobalTheory_AdIsom_isPlIdem_idem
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
theorem _root_.solution {V : HSp D} (w : Pl D.host.E) (β : GL (Fin V.rank) (EAf D)) :
    IsBasisAt V w (lat β) (idem w • β.val) := by
  refine ⟨rfl, idem w, isPlIdem_idem w, by rw [smul_smul, idem_mul_self], fun y => ?_⟩
  rw [← basis_gen (OA D) (idem_mul_self w) (idem_mem w) β y, InCmp, mem_hat_lat]
end GlobalTheory.AdIsom
