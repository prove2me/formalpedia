-- Prove2me | Theorems.hex_18.hex_59.Thm_GlobalTheory_LogBasis_mem_of_mul_mem
-- name    : GlobalTheory.LogBasis.mem_of_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:24:37.483484+00:00
-- url     : https://prove2.me/theorems/1859d1b0-ea06-55b9-a323-70a2839debd9
-- title:
--   Log Basis: mem of mul mem
-- statement:
--   The Log Basis construction uses the mem of mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldBasisToroidalModelSnc.lean#L15-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldBasisToroidalModelSnc.lean#L15-L81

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

theorem GlobalTheory.LogBasis.mem_of_mul_mem {R : Type} [CommRing R] [IsNoetherianRing R] (hQ : ∀ n : ℕ, IsUnit ((n : R) + 1))
    (d : Derivation ℤ R R) (I : Ideal R) (hI : ∀ r ∈ I, d r ∈ I) {t a : R} (ht : d t = 1) (ha : t * a ∈ I) :
    a ∈ I := by sorry
