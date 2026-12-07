-- Prove2me | Theorems.hex_26.hex_38.Thm_PositivityTheory_Rg_BcB_N3_GL2LinkedPair_constInd_apply
-- name    : PositivityTheory.Rg.BcB.N3.GL2LinkedPair.constInd_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:24.675532+00:00
-- url     : https://prove2.me/theorems/263854bc-f91c-5729-89c3-cdbf4d0304e6
-- title:
--   GL2 Linked Pair: const Ind apply
-- statement:
--   The GL2 Linked Pair construction uses the const Ind apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/GL2LinkedPair.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/GL2LinkedPair.lean#L32-L34

import Definitions.hex_0f.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2Intertwining
import Definitions.hex_78.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoUnramTwistOfNoInert
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTorusEigenformOfCompactTorusEigenvector
import Definitions.hex_7e.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2LinkedPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.GL2LinkedPair
open PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem PositivityTheory.Rg.BcB.N3.GL2LinkedPair.constInd_apply (P : Subgroup (GL (Fin n) k)) (σ : Representation ℂ P W) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ)
    (w0 : W) (hw : ∀ p : P, σ p w0 = (detChar (Fin n) χ (p : GL (Fin n) k) : ℂ) • w0) (x : GL (Fin n) k) :
    (constInd P σ χ hχ w0 hw).1.1 x = (detChar (Fin n) χ x : ℂ) • w0 := by sorry
