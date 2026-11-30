-- Prove2me | Theorems.hex_0b.hex_cf.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_jpred_ldu
-- name    : GlobalTheory.CompanionTheory.LbElem.IwahoriLDU.jpred_ldu
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:19:06.207878+00:00
-- url     : https://prove2.me/theorems/0bcf7157-bfa7-5d01-b441-c7b952bd6a4a
-- title:
--   Iwahori LDU: jpred ldu
-- statement:
--   The Iwahori LDU construction uses the jpred ldu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowUnifLeOne.lean#L304-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowUnifLeOne.lean#L304-L357

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Definitions.hex_02.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowUnifLeOne
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_stdBlocks_ones

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial (stdBlocks_ones)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LbElem.IwahoriLDU.jpred_ldu : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (N m : ℕ) (K : Fin N → Subgroup kˣ), PositivityTheory.Lbc.KHyp k N m K → ∀ g : GL (Fin N) k, PositivityTheory.Lbc.JPred k N m K g → ∃ a b c : GL (Fin N) k, a ∈ PositivityTheory.Lbc.Nlo k N ∧ PositivityTheory.Lbc.JPred k N m K a ∧ b ∈ PositivityTheory.Lbc.Tor k N ∧ PositivityTheory.Lbc.JPred k N m K b ∧ c ∈ PositivityTheory.Lbc.Nup k N ∧ PositivityTheory.Lbc.JPred k N m K c ∧ g = a * b * c := by sorry
