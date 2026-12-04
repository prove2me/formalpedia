-- Prove2me | Theorems.hex_48.hex_45.Thm_GlobalTheory_Mem_diag_pair
-- name    : GlobalTheory.Mem.diag_pair
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:35:10.056801+00:00
-- url     : https://prove2.me/theorems/48450ae6-f534-5428-89d9-2489f3967e63
-- title:
--   Mem: diag pair
-- statement:
--   The Mem construction uses the diag pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AuxiliaryFrameNormalizedSpaces.lean#L64-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AuxiliaryFrameNormalizedSpaces.lean#L64-L83

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain
open scoped nonZeroDivisors
open DiagSp
variable (R : Ranks) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
  [Algebra F E] (cm : CMData F E) (T : ℕ) (hT : T.Prime) (pz : E) (hpz : star pz * pz = T)

theorem GlobalTheory.Mem.diag_pair {N n c : ℕ} (h : n + 2 * c ≤ N) (a b a' b' : E) (i j : Fin c) :
    diagForm N (cut N (n + c))
      (Pi.single (⟨n + i, by omega⟩ : Fin N) a + Pi.single (⟨n + c + i, by omega⟩ : Fin N) b)
      (Pi.single (⟨n + j, by omega⟩ : Fin N) a' + Pi.single (⟨n + c + j, by omega⟩ : Fin N) b') =
      if i = j then star a * a' - star b * b' else 0 := by sorry
