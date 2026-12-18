-- Prove2me | Theorems.hex_13.hex_f6.Thm_GlobalTheory_TwV_Xc_MuLL_exists_unitaryOneFiniteAdelic_of_det_normOne
-- name    : GlobalTheory.TwV.Xc.MuLL.exists_unitaryOneFiniteAdelic_of_det_normOne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:41:22.400746+00:00
-- url     : https://prove2.me/theorems/13f6ac4e-5f9d-5c49-aa97-2ba33e9d6397
-- title:
--   Mu LL: exists unitary One Finite Adelic of det norm One
-- statement:
--   The Mu LL construction uses the exists unitary One Finite Adelic of det norm One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepCharacterUniformizingIdeleMemCoeffField.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepCharacterUniformizingIdeleMemCoeffField.lean#L58-L71

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_e0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormOneIdeleOrderOneTrivialElsewhere
import Definitions.hex_e7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GidxFacts
import Definitions.hex_2f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterFiniteIdeleEqProdValuesZpowStatement
import Definitions.hex_85.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdeleIsoComponentZeroOfInfinitelyDivisibleStatement
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatMulDivPowMemIntegralFiniteAdeleStatement
import Definitions.hex_a0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsH90EqOneOffOfNormOneAtSplitPlaceStatement
import Definitions.hex_d3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatCastCoprimeMemHeightOneSpectrumStatement
import Definitions.hex_5b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterUniformizingIdeleMemCoeffField
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.MuLL
open GlobalTheory.TwU (IsAdIso exists_isAdIso)

theorem GlobalTheory.TwV.Xc.MuLL.exists_unitaryOneFiniteAdelic_of_det_normOne (D : D7) (π : (AfE D.host.F D.host.E)ˣ) (hπ : π ∈ U1 (sigD D)) :
    ∃ y : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm, Matrix.GeneralLinearGroup.det y.1 = π := by sorry
