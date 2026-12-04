-- Prove2me | solution 1 for GlobalTheory.exists_mem_mono_cutHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:40:13.130616+00:00
-- url     : https://prove2.me/submissions/ccd2a25e-a647-4977-9e06-63e613f42cdc

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_5c.hex_4e.Thm_GlobalTheory_mono_cutHom_iff
import Theorems.hex_54.hex_41.Thm_GlobalTheory_exists_mem_finite_subset_nonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_4d.hex_b3.Thm_GlobalTheory_QCoh_finite_assPoints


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
variable {X : Scheme.{0}} {L : LB X} {k : Type v} [Field k] [Infinite k] [Algebra k Γ(X, ⊤)]
variable [AlgebraicGeometry.IsNoetherian X] (F : X.Modules) [IsFiniteQC F]
namespace GlobalTheory
theorem _root_.solution (hL : L.IsLB) [Module k L.Sec] [IsScalarTower k Γ(X, ⊤) L.Sec]
    (W : Submodule k L.Sec) (h : ∀ x : X, ∃ s ∈ W, x ∈ nonzeroLocus s) :
    ∃ s ∈ W, Mono (cutHom F hL s) :=
  have ⟨s, hs, h'⟩ := exists_mem_finite_subset_nonzeroLocus W (finite_assPoints F) fun x _ => h x
  ⟨s, hs, (mono_cutHom_iff F hL s).2 h'⟩
end GlobalTheory
