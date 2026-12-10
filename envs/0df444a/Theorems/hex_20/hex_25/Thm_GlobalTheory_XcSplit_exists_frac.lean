-- Prove2me | Theorems.hex_20.hex_25.Thm_GlobalTheory_XcSplit_exists_frac
-- name    : GlobalTheory.XcSplit.exists_frac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:50:31.877166+00:00
-- url     : https://prove2.me/theorems/20251750-f538-58e5-96c7-bf9b978c218f
-- title:
--   Xc Split: exists frac
-- statement:
--   The Xc Split construction uses the exists frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeNotStable.lean#L82-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeNotStable.lean#L82-L138

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_c2.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeNotStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
open scoped WithZero
noncomputable section
open GlobalTheory GlobalTheory.XcSplit
open Topology

theorem GlobalTheory.XcSplit.exists_frac {S K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [Algebra S K] [IsFractionRing S K]
    (ν : Valuation K ℤᵐ⁰) (P : Ideal S) [hp : P.IsPrime] (hP : P ≠ ⊥)
    (hle : ∀ x : S, ν (algebraMap S K x) ≤ 1) (hlt : ∀ x ∈ P, ν (algebraMap S K x) < 1) (z : K) (hz : ν z ≤ 1) :
    ∃ a s : S, s ∉ P ∧ z * algebraMap S K s = algebraMap S K a := by sorry
