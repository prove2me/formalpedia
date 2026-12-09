-- Prove2me | Theorems.hex_48.hex_a2.Thm_GlobalTheory_AutGrowth_KilledFin_finiteDimensional_mapsJ
-- name    : GlobalTheory.AutGrowth.KilledFin.finiteDimensional_mapsJ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:33:18.333175+00:00
-- url     : https://prove2.me/theorems/48a258e3-8ae1-554b-a0cd-72510f2c9904
-- title:
--   Killed Fin: finite Dimensional maps J
-- statement:
--   The Killed Fin construction uses the finite Dimensional maps J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCentreAnnihilatorCompatibleMaps.lean#L81-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCentreAnnihilatorCompatibleMaps.lean#L81-L130

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfCommutingFiniteAlgebraJointEiStatement
import Definitions.hex_cb.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalEigenIntertwinersStatement
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompMemKinfEquivariantAutomorphicMapsStatement
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.AutGrowth GlobalTheory.AutGrowth.KilledFin

theorem GlobalTheory.AutGrowth.KilledFin.finiteDimensional_mapsJ : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (E : Type) [Field E] [NumberField E]
    [IsTotallyComplex E] (a : ℕ) (φ : Sm E a), IsAutForm φ → ∀ L : Subgroup (GL (Fin a) (Af E)),
    IsOpen (L : Set (GL (Fin a) (Af E))) → FiniteDimensional ℂ (mapsJ φ L) := by sorry
