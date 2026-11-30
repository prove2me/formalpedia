-- Prove2me | Theorems.hex_21.hex_37.Thm_Formalism_HermitianLattices_Ext_L3_A5_summable_inv_absNorm_sq
-- name    : Formalism.HermitianLattices.Ext.L3.A5.summable_inv_absNorm_sq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:44:16.804515+00:00
-- url     : https://prove2.me/theorems/21373a75-e430-4d30-a534-c0184ff4815c
-- title:
--   A5: summable inv abs Norm sq
-- statement:
--   The A5 construction uses the summable inv abs Norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/FinitePrimesOfMem.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/UnimodularClassRepresentatives/FinitePrimesOfMem.lean#L19-L27

import Definitions.hex_e3.hex_b1.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocalDensityRatio
import Definitions.hex_93.hex_2c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardFilterResCharLe
import Definitions.hex_cf.hex_4a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SummableSqGeom
import Definitions.hex_9d.hex_02.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FinitePrimesOfMem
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
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.A5
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.HermitianLattices.Ext.L3.A5.summable_inv_absNorm_sq :
    Summable fun 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal} => ((Ideal.absNorm 𝔭.1 : ℝ) ^ 2)⁻¹ := by sorry
