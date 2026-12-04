-- Prove2me | solution 1 for GlobalTheory.Mem.Base.fields_isCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:22:05.861374+00:00
-- url     : https://prove2.me/submissions/714286f4-9195-4c1c-a79c-2de3234f703e

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
import Definitions.hex_69.hex_ec.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_IsCond
import Definitions.hex_19.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FieldsIsConductorPrimesModulus
import Theorems.hex_b6.hex_5e.Thm_UpperTheory_Ram_isCond_condN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
namespace Base
theorem _root_.solution : ∀ (B : Base) (X : PreX B.toPre), B.fields.IsCond (B.primes X).cond := by
  intro B X j
  exact UpperTheory.Ram.isCond_condN B.host j
end Base
end GlobalTheory.Mem
