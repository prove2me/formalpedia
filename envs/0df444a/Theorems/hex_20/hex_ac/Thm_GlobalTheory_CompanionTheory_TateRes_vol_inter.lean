-- Prove2me | Theorems.hex_20.hex_ac.Thm_GlobalTheory_CompanionTheory_TateRes_vol_inter
-- name    : GlobalTheory.CompanionTheory.TateRes.vol_inter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:50.401927+00:00
-- url     : https://prove2.me/theorems/20aca241-8c30-56f2-9ee5-987dae7e37ca
-- title:
--   Tate Res: vol inter
-- statement:
--   The Tate Res construction uses the vol inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L243-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L243-L316

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.TateRes.vol_inter (H : Subgroup (IdeleGroup F)) (hHo : IsOpen (H : Set (IdeleGroup F))) (hHi : H.index ≠ 0)
    (hpr : ∀ t : Fˣ, pr t ∈ H) (hcov : ∀ a : IdeleGroup F, ∃ h ∈ H, a * h⁻¹ ∈ normOneSubgroup F) :
    normOneMeasure F (normOneFundamentalDomain F ∩ {u | (u : IdeleGroup F) ∈ H}) =
      normOneMeasure F (normOneFundamentalDomain F) / (H.index : ℝ≥0∞) := by sorry
