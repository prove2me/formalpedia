-- Prove2me | Theorems.hex_3d.hex_90.Thm_GlobalTheory_SecFactor_transition
-- name    : GlobalTheory.SecFactor.transition
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:05:21.002061+00:00
-- url     : https://prove2.me/theorems/3d90e8cf-f40f-5c03-9297-078c4c71ec5b
-- title:
--   Sec Factor: transition
-- statement:
--   The Sec Factor construction uses the transition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalSectionSmoothPolydisc.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalSectionSmoothPolydisc.lean#L34-L39

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoordStatement
import Definitions.hex_7f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseMapCoordDerivativeNeZeroStatement
import Definitions.hex_9e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSmoothPotentialGlueStatement
import Definitions.hex_03.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.SecFactor
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.SecFactor.transition {A : FinHolAtlas e X} {ψ ψ' : OpenPartialHomeomorph X (Fin e → ℂ)}
    (hψ : IsCompatChart A ψ) (hψ' : IsCompatChart A ψ') :
    AnalyticOnNhd ℂ (ψ' ∘ ψ.symm) (ψ.target ∩ ψ.symm ⁻¹' ψ'.source) := by sorry
