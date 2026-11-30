-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.smul_ne_empty_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:07:28.656967+00:00
-- url     : https://prove2.me/submissions/f0cb3cae-7000-4ad1-9cf4-57a3e0754261

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]
namespace GlobalTheory.CrossOrbit
theorem _root_.solution {S : Finset Γ} (u : Γ) :
    (u • S ≠ ∅ ∧ u • S ≠ Finset.univ) ↔ (S ≠ ∅ ∧ S ≠ Finset.univ) := by
  have h2 : u • S = Finset.univ ↔ S = Finset.univ := by
    constructor
    · intro h
      have := congrArg (fun T : Finset Γ => u⁻¹ • T) h
      simpa [inv_smul_smul, Finset.smul_finset_univ] using this
    · intro h; rw [h, Finset.smul_finset_univ]
  rw [Ne, Ne, Finset.smul_finset_eq_empty, h2]
end GlobalTheory.CrossOrbit
