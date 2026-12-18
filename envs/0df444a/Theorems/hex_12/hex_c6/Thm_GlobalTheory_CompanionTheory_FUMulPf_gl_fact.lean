-- Prove2me | Theorems.hex_12.hex_c6.Thm_GlobalTheory_CompanionTheory_FUMulPf_gl_fact
-- name    : GlobalTheory.CompanionTheory.FUMulPf.gl_fact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:34:29.332769+00:00
-- url     : https://prove2.me/theorems/12c6bca9-9cb9-567b-80ca-082c61d17160
-- title:
--   FUMul Pf: gl fact
-- statement:
--   The FUMul Pf construction uses the gl fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteUnitaryMultiplication.lean#L321-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteUnitaryMultiplication.lean#L321-L350

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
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
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FUMulPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {w : Pl E}
open GlobalTheory.CompanionTheory.SatPow.IwFact

theorem GlobalTheory.CompanionTheory.FUMulPf.gl_fact (hcv : ∀ x, Valued.v (cj w x) = Valued.v x) {g : GLw n w} (hg : g ∈ iwGL n w)
    (hU : g ∈ GU (cj w) n) :
    ∃ p ∈ iwGL n w, p ∈ GU (cj w) n ∧ p ∈ upS (w.adicCompletion E) n ∧
      ∃ m ∈ iwGL n w, m ∈ GU (cj w) n ∧ m ∈ loS (w.adicCompletion E) n ∧ g = p * m := by sorry
