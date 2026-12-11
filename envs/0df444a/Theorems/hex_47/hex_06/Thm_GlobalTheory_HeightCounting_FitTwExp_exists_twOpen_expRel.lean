-- Prove2me | Theorems.hex_47.hex_06.Thm_GlobalTheory_HeightCounting_FitTwExp_exists_twOpen_expRel
-- name    : GlobalTheory.HeightCounting.FitTwExp.exists_twOpen_expRel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:01:56.605591+00:00
-- url     : https://prove2.me/theorems/47064bd2-2043-5781-a49f-6eab4a25c678
-- title:
--   Fit Tw Exp: exists tw Open exp Rel
-- statement:
--   The Fit Tw Exp construction uses the exists tw Open exp Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistedOpenExponent.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTwistedOpenExponent.lean#L12-L19

import Mathlib
import Definitions.hex_d4.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RootsOfUnityRingLeWittIntegers
import Definitions.hex_fc.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityCharacter
import Definitions.hex_da.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistedOpenExponent
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTwExp
set_option maxHeartbeats 8000000

theorem GlobalTheory.HeightCounting.FitTwExp.exists_twOpen_expRel : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D' : D7) (b : NBuilt hL D'), Elem b.D → GlobalTheory.RowTie.ChebSplit b.D.nd → ∃ Tw : TwOpen (withLoc b.L) (chL b.L b.C) (cfL b.L b.cf) (tpL b.L b.tp) (mtL b.L b.M) b.low, ExpRel b.L b.Bs.exp Tw.exp := by sorry
