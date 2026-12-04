-- Prove2me | Theorems.hex_23.hex_40.Thm_GlobalTheory_JointHarm_DeltaEig_regroup
-- name    : GlobalTheory.JointHarm.DeltaEig.regroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:09:50.525766+00:00
-- url     : https://prove2.me/theorems/23400261-a10b-5cc3-ac99-33285d662405
-- title:
--   Delta Eig: regroup
-- statement:
--   The Delta Eig construction uses the regroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L79-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L79-L112

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig

theorem GlobalTheory.JointHarm.DeltaEig.regroup (K U : ℕ → ℂ) (hU : ∀ j, U j ≠ 0) (p q n : ℕ) (hn : p + q ≤ n) (ap am : ℕ → ℕ) :
    (∏ a ∈ Finset.range p, (K a * (U a)⁻¹) ^ ap a) *
      ∏ a ∈ Finset.range q, ((K (p + a))⁻¹ * U (n - 1 - a)) ^ am a =
    (∏ a ∈ Finset.range (p + q), K a ^ (if a < p then (ap a : ℤ) else -(am (a - p) : ℤ))) *
      ∏ j ∈ Finset.range n, U j ^ (-(if j < p then (ap j : ℤ) else 0) +
        (if n - 1 - j < q then (am (n - 1 - j) : ℤ) else 0) + 0) := by sorry
