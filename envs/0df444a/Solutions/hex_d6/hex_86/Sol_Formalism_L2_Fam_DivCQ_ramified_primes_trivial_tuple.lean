-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.ramified_primes_trivial_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:25:11.266056+00:00
-- url     : https://prove2.me/submissions/d6d11a1e-afb2-45ef-858d-08f3a9cabab4

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
import Theorems.hex_51.hex_28.Thm_Formalism_L2_Fam_DivCQ_mem_QpOf
import Theorems.hex_b9.hex_2b.Thm_Formalism_L2_Fam_DivCQ_unrAt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution (Tp : TupTied D C nch) (hf : XiRamFin Tp) : QpOf Tp hf D.what₂.mu0 = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨-, w, -, hw⟩ := (mem_QpOf Tp hf _ p).1 hp
  rw [Tp.trueColumnChoices_heckeChar_reference_eq_one] at hw
  exact hw (unrAt_one w)
end Formalism.L2.Fam.DivCQ
