-- Prove2me | Theorems.hex_00.hex_8e.Thm_Formalism_HermitianLattices_Ext_L3_IdealNormInequalities_summable_resChar_sq
-- name    : Formalism.HermitianLattices.Ext.L3.IdealNormInequalities.summable_resChar_sq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:11:46.236417+00:00
-- url     : https://prove2.me/theorems/008ec902-ea5d-4a36-9104-50235f294912
-- title:
--   Ideal Norm Inequalities: summable res Char sq
-- statement:
--   The Ideal Norm Inequalities construction uses the summable res Char sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/CardFilterResCharLe.lean#L101-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/CardFilterResCharLe.lean#L101-L125

import Mathlib
import Definitions.hex_93.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFilterResCharLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.IdealNormInequalities
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.HermitianLattices.Ext.L3.IdealNormInequalities.summable_resChar_sq :
    Summable (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} => ((resChar P.1 : ℝ) ^ 2)⁻¹) := by sorry
