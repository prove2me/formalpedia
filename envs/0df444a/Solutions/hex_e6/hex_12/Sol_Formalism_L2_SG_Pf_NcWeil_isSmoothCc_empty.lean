-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcWeil.isSmoothCc_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:59:21.449046+00:00
-- url     : https://prove2.me/submissions/b3b1f841-2c79-4b0f-acb4-020c5337e008

import Mathlib
import Definitions.hex_46.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcWeil
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
import Theorems.hex_34.hex_6d.Thm_Formalism_L2_SG_Pf_NcWeil_isSmoothCc_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcWeil
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.UnusedSlot34 Formalism.L2.SG.Volumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n M : ℕ}
namespace Formalism.L2.SG.Pf.NcWeil
theorem _root_.solution (Φinf : (Fin 0 → Fin M → Ainf F ⊗[F] E) → ℂ) : IsSmoothCc F E Φinf := by
  have e : Φinf = fun _ => Φinf default := funext fun X => congrArg Φinf (Subsingleton.elim X default)
  rw [e]
  exact isSmoothCc_const _ (HasCompactSupport.intro' isCompact_univ isClosed_univ fun x hx => absurd (Set.mem_univ x) hx)
end Formalism.L2.SG.Pf.NcWeil
