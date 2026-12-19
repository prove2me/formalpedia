-- Prove2me | Theorems.hex_21.hex_f4.Thm_UpperTheory_Gal_GamX_rkLiftOf
-- name    : UpperTheory.Gal.GamX.rkLiftOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:30:46.15015+00:00
-- url     : https://prove2.me/theorems/21f4b168-2725-5a75-873a-31f5825efb0e
-- title:
--   Gam X: rk Lift Of
-- statement:
--   The Gam X construction uses the rk Lift Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/MixedUnlinkedExponents/RkLiftOf.lean#L44-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/MixedUnlinkedExponents/RkLiftOf.lean#L44-L67

import Definitions.hex_14.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_MixedUnlinkedExponents_GamMixedOf
import Definitions.hex_f6.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedAtValueHeckeCharCompIdeleNorm
import Definitions.hex_59.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeilGroupRestrictExtension
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_00.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_MixedUnlinkedExponents_RkLiftOf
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
open NumberField IsDedekindDomain Polynomial Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.HenQ UpperTheory.V.Z.Bc UpperTheory.V.Published
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL UpperTheory.Zero.LLC UpperTheory.V.Z.Inf UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open GroundTheory.Global.SemiLocal
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open UpperTheory.Gal.GamX

theorem UpperTheory.Gal.GamX.rkLiftOf :
    UpperTheory.Gal.GamX.RkLiftOf := by sorry
