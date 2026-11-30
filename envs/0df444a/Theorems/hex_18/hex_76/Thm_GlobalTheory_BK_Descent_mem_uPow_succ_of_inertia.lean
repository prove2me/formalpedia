-- Prove2me | Theorems.hex_18.hex_76.Thm_GlobalTheory_BK_Descent_mem_uPow_succ_of_inertia
-- name    : GlobalTheory.BK.Descent.mem_uPow_succ_of_inertia
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:25:55.368134+00:00
-- url     : https://prove2.me/theorems/1876ba84-23e9-5fc1-b2fc-117060e95852
-- title:
--   Descent: mem u Pow succ of inertia
-- statement:
--   The Descent construction uses the mem u Pow succ of inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulDescentPhiMemLatticeOfOrbitBound.lean#L88-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulDescentPhiMemLatticeOfOrbitBound.lean#L88-L124

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
open GlobalTheory.BK.Descent
variable {P : PhiMod O K l e a ι} (Δ : Descent P)

theorem GlobalTheory.BK.Descent.mem_uPow_succ_of_inertia {j : ℕ} {w : Vec K a ι} (hw : w ∈ uPow K a ι j)
    (hinv : ∀ ζ, Δ.act (TameGal.inertia ζ) w = w) (hc : ∀ τ, -(j : ZMod e) ∉ Δ.chars τ) :
    w ∈ uPow K a ι (j + 1) := by sorry
