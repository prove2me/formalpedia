-- Prove2me | Theorems.hex_03.hex_b3.Thm_UpperTheory_V_Z_Inf_locUnr
-- name    : UpperTheory.V.Z.Inf.locUnr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T01:22:25.185607+00:00
-- url     : https://prove2.me/theorems/03b3f55d-1627-548a-89c4-630e910cb70e
-- title:
--   Inf: loc Unr
-- statement:
--   The Inf construction uses the loc Unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/LocUnr.lean#L205-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/LocUnr.lean#L205-L212

import Definitions.hex_99.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_HodgeTateFromSandwich
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_f4.hex_28.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_LocUnr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open scoped Classical
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardL GroundTheory.Automorphic.GodementJacquet
open GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.HeckeAlgebra

theorem UpperTheory.V.Z.Inf.locUnr :
    UpperTheory.V.Z.Inf.LocUnr := by sorry
