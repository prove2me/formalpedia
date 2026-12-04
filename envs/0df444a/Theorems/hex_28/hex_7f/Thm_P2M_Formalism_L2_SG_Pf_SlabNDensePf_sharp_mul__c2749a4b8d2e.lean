-- Prove2me | Theorems.hex_28.hex_7f.Thm_P2M_Formalism_L2_SG_Pf_SlabNDensePf_sharp_mul__c2749a4b8d2e
-- name    : P2M_Formalism_L2_SG_Pf_SlabNDensePf_sharp_mul__c2749a4b8d2e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:14:54.84726+00:00
-- url     : https://prove2.me/theorems/287f4485-6ea5-5b16-bd4b-bbd82cb999ce
-- title:
--   P2 M Formalism L2 SG Pf Slab NDense Pf sharp mul  c2749a4b8d2e: P2 M Formalism L2 SG Pf Slab NDense Pf sharp mul  c2749a4b8d2e
-- statement:
--   The P2 M Formalism L2 SG Pf Slab NDense Pf sharp mul  c2749a4b8d2e construction uses the P2 M Formalism L2 SG Pf Slab NDense Pf sharp mul  c2749a4b8d2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabNDenseFin.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabNDenseFin.lean#L21-L25

import Mathlib
import Definitions.hex_ba.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseSteps
import Definitions.hex_be.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseRat
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_61.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictLat
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K] [StarRing K] [Invertible (2 : K)]
variable {J J' : Matrix ι ι K}

theorem P2M_Formalism_L2_SG_Pf_SlabNDensePf_sharp_mul__c2749a4b8d2e (h : J * J' = 1) (A B : Matrix ι ι K) : sharp J J' (A * B) = sharp J J' B * sharp J J' A := by sorry

alias «Formalism».«L2».«SG».«Pf».«SlabNDensePf».«sharp_mul'» := P2M_Formalism_L2_SG_Pf_SlabNDensePf_sharp_mul__c2749a4b8d2e
