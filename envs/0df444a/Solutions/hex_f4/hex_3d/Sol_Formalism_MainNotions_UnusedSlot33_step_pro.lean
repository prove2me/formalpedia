-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.step_pro
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:21:17.614213+00:00
-- url     : https://prove2.me/submissions/c4cd7c22-8fd1-474c-9c6d-56b061261c4f

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_bc.hex_4c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ExistsOpenNormalOrderOf
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_30.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UnitaryKronecker
import Definitions.hex_ca.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneSevenOfFiniteOrder
import Theorems.hex_73.hex_1b.Thm_Formalism_MainNotions_UnusedSlot33_gl_topGroup
import Theorems.hex_b7.hex_46.Thm_Formalism_MainNotions_UnusedSlot33_gl_td
import Theorems.hex_96.hex_36.Thm_Formalism_MainNotions_UnusedSlot33_proG_order

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions
variable {F E : Type} [Field F] [Field E] [Algebra F E] {k : ℕ}
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution {T : Type} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    [TotallyDisconnectedSpace T] (g : ℕ) (hg : g.Prime) (Uw : Subgroup (GL (Fin k) T))
    (h : IsProG g Uw) (x : GL (Fin k) T) (hx : x ∈ Uw) (hfin : IsOfFinOrder x) :
    ∃ m : ℕ, orderOf x = g ^ m := by
  haveI := gl_topGroup (k := k) (T := T)
  haveI := gl_td (k := k) (T := T)
  exact proG_order g hg Uw h x hx hfin
end Formalism.MainNotions.UnusedSlot33
