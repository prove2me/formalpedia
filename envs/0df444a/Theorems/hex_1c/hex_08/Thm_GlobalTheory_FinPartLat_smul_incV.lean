-- Prove2me | Theorems.hex_1c.hex_08.Thm_GlobalTheory_FinPartLat_smul_incV
-- name    : GlobalTheory.FinPartLat.smul_incV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:09:08.699056+00:00
-- url     : https://prove2.me/theorems/1c088dac-a6e9-5f15-bb20-e57bfcd46924
-- title:
--   Fin Part Lat: smul inc V
-- statement:
--   The Fin Part Lat construction uses the smul inc V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionStableBaseChange.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionStableBaseChange.lean#L28-L31

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_eb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.FinPartLat
open scoped TensorProduct Matrix
open IsDedekindDomain

theorem GlobalTheory.FinPartLat.smul_incV {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (a : AF F) (x : Fin n → E) (i : Fin n) : (a • GlobalTheory.ThK.incV F x) i = a ⊗ₜ[F] x i := by sorry
