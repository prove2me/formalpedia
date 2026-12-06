-- Prove2me | Theorems.hex_47.hex_b7.Thm_GlobalTheory_OrbFinP_finConj_res
-- name    : GlobalTheory.OrbFinP.finConj_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:46:46.971262+00:00
-- url     : https://prove2.me/theorems/47b79a43-05af-5d47-b6c7-b5cfe94c1e91
-- title:
--   Orb Fin P: fin Conj res
-- statement:
--   The Orb Fin P construction uses the fin Conj res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerFiniteDecomposition.lean#L127-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerFiniteDecomposition.lean#L127-L133

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_fc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatesSeparableMatrixCompactModCentralizer
import Definitions.hex_f0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIffIntegralEntries
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKintIff
import Definitions.hex_5b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecompositionStatement
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerFiniteDecomposition
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinP
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.OrbFinP.finConj_res (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [hK : FiniteDimensional ℚ_[p] K] (n r : ℕ)
    (hr : 0 < r) (g : GL (Fin n) K) (hg : (g : Matrix (Fin n) (Fin n) K).charpoly.Separable) :
    FinConj (Kres p K n r) (GeneralLinearGroup.map (inclK p K r).toRingHom g) := by sorry
