-- Prove2me | Theorems.hex_2c.hex_15.Thm_GlobalTheory_DSSU_Local_rd_congr
-- name    : GlobalTheory.DSSU.Local.rd_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:32:46.546486+00:00
-- url     : https://prove2.me/theorems/2c15e5bd-b979-5890-bd16-155fb2ef088c
-- title:
--   Local: rd congr
-- statement:
--   The Local construction uses the rd congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFreeDerivCongrOnUnitaryGroup.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFreeDerivCongrOnUnitaryGroup.lean#L45-L51

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_28.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFreeDerivCongrOnUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DSSU GlobalTheory.DSSU.Local
variable {n : ℕ}

theorem GlobalTheory.DSSU.Local.rd_congr (ε : Fin n → Bool) {X g : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (h0 : X.trace = 0)
    {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ → ℂ} (h : ∀ g ∈ SUset ε, G₁ g = G₂ g) (hg : g ∈ SUset ε) :
    Rd X G₁ g = Rd X G₂ g := by sorry
