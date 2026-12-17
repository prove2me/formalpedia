-- Prove2me | Theorems.hex_32.hex_2d.Thm_GlobalTheory_LogBasis_prod_mem_span
-- name    : GlobalTheory.LogBasis.prod_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:20:07.579648+00:00
-- url     : https://prove2.me/theorems/322d0314-612f-51e6-b477-e515197e5510
-- title:
--   Log Basis: prod mem span
-- statement:
--   The Log Basis construction uses the prod mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldBasisToroidalModelSnc.lean#L83-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldBasisToroidalModelSnc.lean#L83-L92

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_9b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSequenceExtendCoords
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldBasisToroidalModelSnc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.LogBasis

theorem GlobalTheory.LogBasis.prod_mem_span {R ι : Type} [CommRing R] (d : Derivation ℤ R R) (t : ι → R) (s : Finset ι)
    (h : ∀ i ∈ s, t i ∣ d (t i)) : ∏ i ∈ s, t i ∣ d (∏ i ∈ s, t i) := by sorry
