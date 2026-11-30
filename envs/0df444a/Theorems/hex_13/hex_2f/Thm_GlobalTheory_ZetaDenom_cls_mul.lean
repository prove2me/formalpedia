-- Prove2me | Theorems.hex_13.hex_2f.Thm_GlobalTheory_ZetaDenom_cls_mul
-- name    : GlobalTheory.ZetaDenom.cls_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:53:09.270181+00:00
-- url     : https://prove2.me/theorems/132f7571-5455-4b0a-b5c7-3e1bec6355d9
-- title:
--   Zeta Denom: cls mul
-- statement:
--   The Zeta Denom construction uses the cls mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateWideInd.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateWideInd.lean#L23-L25

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ZetaDenom
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ZetaDenom.cls_mul {I J : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : cls (I * J) = cls I * cls J := by sorry
