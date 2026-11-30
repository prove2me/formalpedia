-- Prove2me | solution 1 for GlobalTheory.SpehRigid.eq_of_bind_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:00:42.041216+00:00
-- url     : https://prove2.me/submissions/49b87b09-8dd2-4e9d-9521-ebb815da7a40

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_ec.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricDiscreteSelfDualMultOneOfIsobaricSumMult
import Theorems.hex_2d.hex_e1.Thm_GlobalTheory_SpehRigid_count_bind_seg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.SpehRigid
namespace GlobalTheory.SpehRigid
theorem _root_.solution {C : Type} (P P' : Multiset (C × ℕ)) (h : ∀ p ∈ P, 1 ≤ p.2) (h' : ∀ p ∈ P', 1 ≤ p.2)
    (e : P.bind seg = P'.bind seg) : P = P' := by
  classical
  ext ⟨c, d⟩
  by_cases hd : 1 ≤ d
  · have h1 := count_bind_seg P c d hd
    have h2 := count_bind_seg P' c d hd
    rw [e] at h1
    omega
  · rw [Multiset.count_eq_zero_of_notMem fun hm => hd (h _ hm),
      Multiset.count_eq_zero_of_notMem fun hm => hd (h' _ hm)]
end GlobalTheory.SpehRigid
