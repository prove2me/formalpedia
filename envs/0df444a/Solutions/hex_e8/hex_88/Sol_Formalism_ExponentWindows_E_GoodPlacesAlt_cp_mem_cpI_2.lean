-- Prove2me | solution 2 for Formalism.ExponentWindows.E.GoodPlacesAlt.cp_mem_cpI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:40:44.510265+00:00
-- url     : https://prove2.me/submissions/89c79cb2-413d-4031-a609-87ee8bd9eff2

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O]
theorem solution {l : O} {m : ℕ} {f : PowerSeries O} :
    f ∈ cpI l m ↔ ∀ k, k < m → l ^ (m - k) ∣ coeff k f := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
