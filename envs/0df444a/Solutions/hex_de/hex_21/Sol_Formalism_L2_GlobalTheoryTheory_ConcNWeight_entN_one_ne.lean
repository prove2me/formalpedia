-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcNWeight.entN_one_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:41:28.497351+00:00
-- url     : https://prove2.me/submissions/56cf86e5-7ef7-4964-8221-730e0eff669b

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_4a.hex_0a.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropertyWOfEstimates
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcNWeight
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.factG
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.neZeroG
namespace Formalism.L2.GlobalTheoryTheory.ConcNWeight
theorem _root_.solution {A : Type} [Zero A] [One A] {N : ℕ} {a b : ℕ} (h : a ≠ b) :
    entN (1 : Matrix (Fin N) (Fin N) A) a b = 0 := by
  unfold entN
  split_ifs with h'
  · exact Matrix.one_apply_ne (fun he => h (congrArg Fin.val he))
  · rfl
end Formalism.L2.GlobalTheoryTheory.ConcNWeight
