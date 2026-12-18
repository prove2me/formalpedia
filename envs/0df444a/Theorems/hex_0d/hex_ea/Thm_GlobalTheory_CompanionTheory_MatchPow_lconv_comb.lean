-- Prove2me | Theorems.hex_0d.hex_ea.Thm_GlobalTheory_CompanionTheory_MatchPow_lconv_comb
-- name    : GlobalTheory.CompanionTheory.MatchPow.lconv_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:03.047174+00:00
-- url     : https://prove2.me/theorems/0dea9b79-6be8-5dd3-94d1-e9efd91d8604
-- title:
--   Match Pow: lconv comb
-- statement:
--   The Match Pow construction uses the lconv comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingTransferOf.lean#L421-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingTransferOf.lean#L421-L454

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open Formalism.UG (qV)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchPow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.MatchPow.lconv_comb (hFU : FUMul) (hU : Unr E) {w : Pl E} (hw : ¬ IsSplitAt w) {n : ℕ} {b : GLw n w} (hb : IsWitt n w b)
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : IsUnifAt ϖ) {J J' : Type} [Fintype J] [Fintype J'] (c : J → ℂ)
    (x : J → Fin n → ℤ) (c' : J' → ℂ) (x' : J' → Fin n → ℤ)
    (hx : ∀ j, StrictAnti (x j) ∧ Cone (lOf (x j))) (hx' : ∀ j, StrictAnti (x' j) ∧ Cone (lOf (x' j))) (r : ℂ) :
    lconv (fun γ => ∑ j, c j * fU n w b ϖ (lOf (x j)) γ) (fun γ => r * ∑ j, c' j * fU n w b ϖ (lOf (x' j)) γ) =
      fun γ => (r * alpha n w b) * ∑ p : J × J', (c p.1 * c' p.2) * fU n w b ϖ (lOf (x p.1 + x' p.2)) γ := by sorry
