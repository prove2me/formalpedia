-- Prove2me | solution 1 for GlobalTheory.NModHigh.isoProj_mem_uL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:41.569278+00:00
-- url     : https://prove2.me/submissions/f2955f3a-4489-4069-9519-90664b1bbf29

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_9b.hex_a7.Thm_GlobalTheory_NModHigh_isoCoef_mem_A
import Theorems.hex_5a.hex_5c.Thm_GlobalTheory_NModHigh_act_mem_uL
import Theorems.hex_3a.hex_d2.Thm_GlobalTheory_NModHigh_smulTot_mem_uL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_404
namespace GlobalTheory.NModHigh
theorem _root_.solution {P : PhiMod O K l e a ι} (Δ : Descent P) (c : ZMod e) (i : ℕ)
    {v : Vec K a ι} (hv : v ∈ uL P i) : isoProj Δ c v ∈ uL P i :=
  Submodule.sum_mem _ fun ζ _ => smulTot_mem_uL P (isoCoef_mem_A c ζ) i (act_mem_uL Δ _ i hv)
end GlobalTheory.NModHigh
