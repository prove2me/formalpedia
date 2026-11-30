-- Prove2me | Theorems.hex_08.hex_5f.Thm_GlobalTheory_ParamLabel_RootPolyFactor_rootsBar_prod
-- name    : GlobalTheory.ParamLabel.RootPolyFactor.rootsBar_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:27:54.946136+00:00
-- url     : https://prove2.me/theorems/085f0760-90a9-4ae7-90b0-30def0d1dc14
-- title:
--   Root Poly Factor: roots Bar prod
-- statement:
--   The Root Poly Factor construction uses the roots Bar prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitRootPolynomialFactorization.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitRootPolynomialFactorization.lean#L26-L30

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_08.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitRootPolynomialFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.ParamLabel GlobalTheory.ParamLabel.RootPolyFactor
open GlobalTheory.GoodCharsCompare

theorem GlobalTheory.ParamLabel.RootPolyFactor.rootsBar_prod {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι) (φ : ι → (ZMod p)[X])
    (h : ∀ c, (φ c).Monic) {z : Fbar p} :
    z ∈ Formalism.CyclotomicNorms.rootsBar (∏ c ∈ s, φ c) ↔ ∃ c ∈ s, z ∈ Formalism.CyclotomicNorms.rootsBar (φ c) := by sorry
