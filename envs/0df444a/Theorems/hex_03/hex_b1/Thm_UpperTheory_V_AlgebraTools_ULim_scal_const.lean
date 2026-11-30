-- Prove2me | Theorems.hex_03.hex_b1.Thm_UpperTheory_V_AlgebraTools_ULim_scal_const
-- name    : UpperTheory.V.AlgebraTools.ULim.scal_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:27:55.463174+00:00
-- url     : https://prove2.me/theorems/03b1b04d-b8be-4eaf-9a03-40f49971414f
-- title:
--   ULim: scal const
-- statement:
--   The ULim construction uses the scal const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/UltraDefs.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/UltraDefs.lean#L56-L58

import Mathlib
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {ι R : Type} [CommRing R] (F : Filter ι) (I : ℕ → Ideal R)
  (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

theorem UpperTheory.V.AlgebraTools.ULim.scal_const (r : R) (x : ULim F I M) : ULim.scal F I M (fun _ => r) x = r • x := by sorry
