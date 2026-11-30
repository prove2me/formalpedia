-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviChain.Th_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:17:43.349028+00:00
-- url     : https://prove2.me/submissions/985a5912-0f4a-494b-bfd1-2d2a8de46f41

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
import Theorems.hex_31.hex_e1.Thm_GlobalTheory_CompanionTheory_LeviChain_lift_mem
import Theorems.hex_47.hex_5e.Thm_GlobalTheory_CompanionTheory_LeviChain_cT_mem
import Theorems.hex_2a.hex_38.Thm_GlobalTheory_CompanionTheory_LeviChain_dT_mem
import Theorems.hex_1b.hex_a3.Thm_GlobalTheory_CompanionTheory_LeviChain_Th_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviChain
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ} {x : Cn n V}
namespace GlobalTheory.CompanionTheory.LeviChain
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ V) (p q : Fin n) (hx : x ∈ SU V lev) :
    Th lev E p q x ∈ SU V lev := by
  rw [Th_apply]
  exact add_mem (lift_mem _ hx) (sub_mem (sum_mem fun r _ => dT_mem p r (cT_mem q r hx))
    (sum_mem fun r _ => dT_mem r q (cT_mem r p hx)))
end GlobalTheory.CompanionTheory.LeviChain
