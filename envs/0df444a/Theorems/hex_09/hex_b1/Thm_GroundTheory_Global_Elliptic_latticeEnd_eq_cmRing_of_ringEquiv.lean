-- Prove2me | Theorems.hex_09.hex_b1.Thm_GroundTheory_Global_Elliptic_latticeEnd_eq_cmRing_of_ringEquiv
-- name    : GroundTheory.Global.Elliptic.latticeEnd_eq_cmRing_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:17.10708+00:00
-- url     : https://prove2.me/theorems/09b17452-dbab-5f20-8af8-0491bd259546
-- title:
--   Elliptic: lattice End eq cm Ring of ring Equiv
-- statement:
--   The Elliptic construction uses the lattice End eq cm Ring of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L301-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean#L301-L344

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.latticeEnd_eq_cmRing_of_ringEquiv (L : PeriodPair) (e : latticeEnd L ≃+* 𝓞 K) :
    latticeEnd L = cmRing σ := by sorry
