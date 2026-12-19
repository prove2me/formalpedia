-- Prove2me | Theorems.hex_2a.hex_08.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_suppTw
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.suppTw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:52:11.262144+00:00
-- url     : https://prove2.me/theorems/2a081db0-5476-581f-8be4-5ad6b8b070b8
-- title:
--   Imaginary Quadratic Eta Character: supp Tw
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the supp Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/SuppTw.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/SuppTw.lean#L80-L85

import Definitions.hex_6c.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_WinUpDown
import Definitions.hex_fd.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_SuppFacts
import Definitions.hex_1a.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_SuppTw
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.HenQ UpperTheory.V.Z.Bc UpperTheory.V.Published
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL UpperTheory.Zero.LLC UpperTheory.V.Z.Inf UpperTheory.V.Z.Gam
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.suppTw :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.SuppTw := by sorry
