-- Prove2me | Theorems.hex_12.hex_5b.Thm_GlobalTheory_GaussMod_gaussSumAt_normSq
-- name    : GlobalTheory.GaussMod.gaussSumAt_normSq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:05:29.245769+00:00
-- url     : https://prove2.me/theorems/125b1181-36ef-570a-bb92-13f95b7a7ee7
-- title:
--   Gauss Mod: gauss Sum At norm Sq
-- statement:
--   The Gauss Mod construction uses the gauss Sum At norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeLocalGaussSumNormSqEqAbsNormPow.lean#L33-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeLocalGaussSumNormSqEqAbsNormPow.lean#L33-L134

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_b9.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussUnitsNormSq
import Definitions.hex_c8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPowOfPsiAtTrivial
import Definitions.hex_15.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntWitness
import Definitions.hex_ae.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLocalGaussSumNormSqEqAbsNormPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps
open Formalism.L2.Host (atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.GaussMod
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.GaussMod.gaussSumAt_normSq (χ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (a : ℕ) (c : Eˣ) (ha : a ≠ 0) (hE : ExpAt χ w a)
    (hu : IsUnitary χ) (hc : w.valuation E (c : E) = WithZero.exp (-((a + diffExp w : ℕ) : ℤ))) :
    ‖gaussSumAt χ w a c‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ) ^ a := by sorry
