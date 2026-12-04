-- Prove2me | Theorems.hex_17.hex_de.Thm_P2M_GlobalTheory_CommonQuot_snd_pair__a9e6d8a04cbb
-- name    : P2M_GlobalTheory_CommonQuot_snd_pair__a9e6d8a04cbb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:47:27.226834+00:00
-- url     : https://prove2.me/theorems/17de9988-7b6d-5efe-a585-0b39c05c6462
-- title:
--   P2 M Global Theory Common Quot snd pair  a9e6d8a04cbb: P2 M Global Theory Common Quot snd pair  a9e6d8a04cbb
-- statement:
--   The P2 M Global Theory Common Quot snd pair  a9e6d8a04cbb construction uses the P2 M Global Theory Common Quot snd pair  a9e6d8a04cbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L393-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L393-L393

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}

theorem P2M_GlobalTheory_CommonQuot_snd_pair__a9e6d8a04cbb (M M' : GKMod p q) (x : M.V) (x' : M'.V) : sndP M M' (pairP M M' x x') = x' := by sorry

alias «GlobalTheory».«CommonQuot».«snd_pair₂» := P2M_GlobalTheory_CommonQuot_snd_pair__a9e6d8a04cbb
