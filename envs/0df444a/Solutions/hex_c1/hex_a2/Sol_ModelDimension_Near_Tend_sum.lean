-- Prove2me | solution 1 for ModelDimension.Near.Tend.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:22:48.795981+00:00
-- url     : https://prove2.me/submissions/45c221f4-e379-46b0-bc04-5589a8bd2969

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv
import Theorems.hex_3b.hex_fb.Thm_ModelDimension_Near_Tend_add
import Theorems.hex_ca.hex_38.Thm_ModelDimension_Near_tend_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K] [Algebra V K]
  [IsFractionRing V K] {S : Type} [CommRing S] (ψ : S →+* K)
variable {V ψ}
namespace ModelDimension.Near
namespace Tend
theorem _root_.solution {I : Type} (s : Finset I) {a : I → (S →+* K) → K} {b : I → K} (h : ∀ i, Tend V ψ (a i) (b i)) :
    Tend V ψ (fun ψ' => ∑ i ∈ s, a i ψ') (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tend_const (V := V) (ψ := ψ) (0 : K))
  | insert i s hi ih =>
    have h2 := (h i).add ih
    simpa [Finset.sum_insert hi] using h2
end Tend
end ModelDimension.Near
