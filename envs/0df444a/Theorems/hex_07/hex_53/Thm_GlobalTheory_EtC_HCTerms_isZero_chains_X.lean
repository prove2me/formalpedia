-- Prove2me | Theorems.hex_07.hex_53.Thm_GlobalTheory_EtC_HCTerms_isZero_chains_X
-- name    : GlobalTheory.EtC.HCTerms.isZero_chains_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:25:24.552157+00:00
-- url     : https://prove2.me/theorems/07536fd1-1031-5caf-ae52-2aad00d53552
-- title:
--   HCTerms: is Zero chains X
-- statement:
--   The HCTerms construction uses the is Zero chains X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HCXBijective.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HCXBijective.lean#L19-L23

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HCXBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.HCTerms
variable (R : Type) [CommRing R]

theorem GlobalTheory.EtC.HCTerms.isZero_chains_X (E : Spc) (p : ℤ) (hp : 0 < p) : IsZero (((chains R).obj E).X p) := by sorry
