-- Prove2me | Theorems.hex_3d.hex_12.Thm_GlobalTheory_ZpHomAdic_isHausdorff_dvr
-- name    : GlobalTheory.ZpHomAdic.isHausdorff_dvr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:12:51.988352+00:00
-- url     : https://prove2.me/theorems/3d120a4b-3aa4-5b6c-9d4b-16de1b02a6fb
-- title:
--   Zp Hom Adic: is Hausdorff dvr
-- statement:
--   The Zp Hom Adic construction uses the is Hausdorff dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPadicIntRingHomCongrToZModPow.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPadicIntRingHomCongrToZModPow.lean#L35-L42

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_53.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicIntRingHomCongrToZModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
open GlobalTheory GlobalTheory.ZpHomAdic
open IsLocalRing Filter Topology

theorem GlobalTheory.ZpHomAdic.isHausdorff_dvr {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsHausdorff (maximalIdeal O) O := by sorry
