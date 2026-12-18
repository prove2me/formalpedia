-- Prove2me | Theorems.hex_45.hex_cc.Thm_GlobalTheory_HeckeFinVal_loc_eq_val_zpow
-- name    : GlobalTheory.HeckeFinVal.loc_eq_val_zpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:48:11.994487+00:00
-- url     : https://prove2.me/theorems/45cc9dd3-a394-54f8-90db-ae5e2f5e6868
-- title:
--   Hecke Fin Val: loc eq val zpow
-- statement:
--   The Hecke Fin Val construction uses the loc eq val zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharacterFiniteIdeleEqProdValuesZpow.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharacterFiniteIdeleEqProdValuesZpow.lean#L18-L33

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_e0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormOneIdeleOrderOneTrivialElsewhere
import Definitions.hex_a0.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HeckeLocalProduct_PvLocalSelf
import Definitions.hex_ed.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterFiniteIdeleEqProdValuesZpow
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeFinVal
open Neutral.B1 Formalism.L2.Host PI.HeckeProdW

theorem GlobalTheory.HeckeFinVal.loc_eq_val_zpow {L : Type} [Field L] [NumberField L] (χ : HChar L) (P : HeightOneSpectrum (𝓞 L))
    (hP : χ.UnrAt P) (x : (P.adicCompletion L)ˣ) : ∃ k : ℤ, χ.loc P x = χ.val P ^ k := by sorry
