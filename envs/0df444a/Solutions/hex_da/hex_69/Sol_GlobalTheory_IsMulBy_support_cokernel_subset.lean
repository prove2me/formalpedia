-- Prove2me | solution 1 for GlobalTheory.IsMulBy.support_cokernel_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:07:15.617911+00:00
-- url     : https://prove2.me/submissions/64160045-c0d5-4402-b8c2-ed8753241349

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_aa.hex_e0.Thm_P2M_GlobalTheory_IsMulBy_stalkLinear___eq_zero_iff_3ed05f9940e8
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_Cartier_mem_nonzeroLocus_iff
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_bf.hex_31.Thm_GlobalTheory_QCoh_notMem_support_iff
import Theorems.hex_da.hex_5a.Thm_GlobalTheory_QCoh_stalkLinear_surjective
import Theorems.hex_d8.hex_8a.Thm_GlobalTheory_QCoh_support_subset_of_epi
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} {F G : X.Modules}
open GlobalTheory.IsMulBy
variable {φ : G ⟶ F} {s : L.Sec}
namespace GlobalTheory.IsMulBy
theorem _root_.solution (H : IsMulBy φ s) :
    support (cokernel φ) ⊆ support F \ nonzeroLocus s := fun x hx => by
  refine ⟨support_subset_of_epi (cokernel.π φ) hx, fun hs => notMem_support_iff.2 ?_ hx⟩
  obtain ⟨i, hi⟩ := exists_chart_of_mem_nonzeroLocus hs
  obtain ⟨u, hu⟩ := (X.mem_basicOpen _ x hi).1 ((Cartier.mem_nonzeroLocus_iff s i hi).1 hs)
  refine subsingleton_of_forall_eq 0 fun t => ?_
  obtain ⟨t, rfl⟩ := stalkLinear_surjective (cokernel.π φ) x t
  exact (H.stalkLinear_π_eq_zero_iff i hi t).2 ⟨u⁻¹ • t, by
    rw [← hu, ← Units.smul_def, smul_inv_smul]⟩
end GlobalTheory.IsMulBy
