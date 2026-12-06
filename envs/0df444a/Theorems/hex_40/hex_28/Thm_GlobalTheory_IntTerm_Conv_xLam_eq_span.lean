-- Prove2me | Theorems.hex_40.hex_28.Thm_GlobalTheory_IntTerm_Conv_xLam_eq_span
-- name    : GlobalTheory.IntTerm.Conv.xLam_eq_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:20.967508+00:00
-- url     : https://prove2.me/theorems/402857af-e796-5140-883c-dfdbf874fc65
-- title:
--   Conv: x Lam eq span
-- statement:
--   The Conv construction uses the x Lam eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeUnimodular.lean#L121-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeUnimodular.lean#L121-L130

import Mathlib
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Definitions.hex_6e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubMemDifferentIdeal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_da.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair GlobalTheory.IntTerm Formalism.BasicNotions IsDedekindDomain
open Formalism.MainNotions.S (FlagG XS ddS FrameOK)
open Formalism.MainNotions.S.Lat (LFlag hS Tu gS XLam IsFixedConv FixedHyp)
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm GlobalTheory.IntTerm.Conv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
  {Λ : Submodule (𝓞 E) (Fin S.rank → E)} {F : LFlag S r T}
variable (h : IntFrame (starRingEnd E) S.gram T Λ (coMat S (Formalism.MainNotions.S.Lat.frame F)))
include h

theorem GlobalTheory.IntTerm.Conv.xLam_eq_span : XLam (latV S Λ) F =
    Submodule.span (𝓞 E) {y | ∃ (a : Fin r) (x : E), x ∈ dInv E (r - a) ∧ y = x • F.fl.e a} := by sorry
