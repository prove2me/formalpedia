-- Prove2me | solution 3 for GroundTheory.Global.decomposition_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:54:27.183837+00:00
-- url     : https://prove2.me/submissions/b02a7905-74b8-4c23-ba39-1496942140bc

import Mathlib
import Definitions.hex_63.hex_35.Def_GroundTheory_GlobalFields_HerbrandQuotients_CycTate
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_a4.hex_eb.Def_GroundTheory_LocalFields_HerbrandLocal
import Definitions.hex_57.hex_69.Def_GroundTheory_LocalFields_UnramifiedNorms
import Definitions.hex_eb.hex_6e.Def_GroundTheory_LocalFields_HerbrandCyclic
import Definitions.hex_f5.hex_08.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField ValuativeRel GroundTheory.GroupCoh
open scoped Pointwise
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]
  (w : HeightOneSpectrum (𝓞 L))
variable {w}
theorem solution (σ : MulAction.stabilizer Gal(L/K) w.asIdeal)
    (x : w.adicCompletion L) :
    σ • x = adicCompletionRingHomOf w σ.1 (smul_asIdeal_of_mem_stabilizer w σ) x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold adicCompletionRingHomOf; try unfold smul_asIdeal_of_mem_stabilizer; first | rfl | simp_all | ring | omega | grind | aesop)
