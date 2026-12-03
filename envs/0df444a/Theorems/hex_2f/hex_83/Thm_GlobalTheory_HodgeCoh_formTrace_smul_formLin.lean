-- Prove2me | Theorems.hex_2f.hex_83.Thm_GlobalTheory_HodgeCoh_formTrace_smul_formLin
-- name    : GlobalTheory.HodgeCoh.formTrace_smul_formLin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:05.181773+00:00
-- url     : https://prove2.me/theorems/2f834cb8-8aad-5457-804c-1c687f846e67
-- title:
--   Hodge Coh: form Trace smul form Lin
-- statement:
--   The Hodge Coh construction uses the form Trace smul form Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L154-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L154-L158

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable (k B B' : Type) [CommRing k] [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
  [Algebra B B'] [IsScalarTower k B B']
variable [Module.Finite B B'] [Algebra.Etale B B']

theorem GlobalTheory.HodgeCoh.formTrace_smul_formLin {j : ℕ} (b : B') (x : Om k B j) :
    formTrace k B B' j (b • formLin k B B' j x) = etTrace B B' b • x := by sorry
