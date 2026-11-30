-- Prove2me | Theorems.hex_2a.hex_5f.Thm_GlobalTheory_LatTorsFinite_finite_quot_of_isOpen
-- name    : GlobalTheory.LatTorsFinite.finite_quot_of_isOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:44:11.919852+00:00
-- url     : https://prove2.me/theorems/2a5fd674-11c6-4b39-bdff-837c3606aed4
-- title:
--   Lat Tors Finite: finite quot of is Open
-- statement:
--   The Lat Tors Finite construction uses the finite quot of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinitePowSmulTorsionLatticeQuotient.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinitePowSmulTorsionLatticeQuotient.lean#L12-L23

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_57.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePowSmulTorsionLatticeQuotient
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
noncomputable section
open GlobalTheory GlobalTheory.LatTorsFinite

theorem GlobalTheory.LatTorsFinite.finite_quot_of_isOpen {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
    [CompactSpace O] (I : Ideal O) (hI : IsOpen (I : Set O)) : Finite (O ⧸ I) := by sorry
