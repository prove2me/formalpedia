-- Prove2me | solution 1 for DiscreteGroups.sglob.DzPin.sum_units_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:20:39.398885+00:00
-- url     : https://prove2.me/submissions/c4386653-a1a6-4097-85f1-eec934ca3e47

import Mathlib
import Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin
namespace DiscreteGroups.sglob.DzPin
theorem _root_.solution {K : Type*} [Field K] [Fintype K] [DecidableEq K] (F : K → ℂ) (hF : F 0 = 0) :
    ∑ u : Kˣ, F u = ∑ x : K, F x := by
  rw [← Finset.sum_erase Finset.univ hF,
    Finset.sum_subtype (Finset.univ.erase (0 : K)) (p := fun x => x ≠ 0) (by simp) F]
  exact Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)
end DiscreteGroups.sglob.DzPin
