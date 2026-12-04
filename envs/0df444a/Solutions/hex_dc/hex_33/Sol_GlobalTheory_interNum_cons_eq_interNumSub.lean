-- Prove2me | solution 1 for GlobalTheory.interNum_cons_eq_interNumSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:28:13.01098+00:00
-- url     : https://prove2.me/submissions/50c75216-0b26-4bc3-baf4-4997d5bf69d7

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_53.hex_6d.Thm_GlobalTheory_exists_cut_structureModule_iso
import Theorems.hex_71.hex_a0.Thm_GlobalTheory_interNum_cons_eq_interNum_cut
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_fe.hex_b5.Thm_GlobalTheory_interNum_congr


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
variable {X : Scheme.{0}} {L : LB X} (F : X.Modules) (hL : L.IsLB) (s : L.Sec)
variable {k : Type v} [Field k] [Algebra k Γ(X, ⊤)] [Mono (cutHom F hL s)] {F}
  {d : ℕ} {P : Fin d → LB X}
omit [Mono (cutHom F hL s)]
namespace GlobalTheory
theorem _root_.solution [Mono (cutHom (structureModule X) hL s)]
    (hP : ∀ i, (P i).IsLB) (h : FiniteCohTwists k (structureModule X)) :
    interNum k (structureModule X) (Fin.cons L P : Fin (d + 1) → LB X) =
      interNumSub k (secIdeal hL s) P := by
  obtain ⟨e, -⟩ := exists_cut_structureModule_iso hL s
  rw [interNum_cons_eq_interNum_cut hL s hP h, interNum_congr k e]
  rfl
end GlobalTheory
