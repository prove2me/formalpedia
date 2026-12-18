-- Prove2me | Theorems.hex_08.hex_61.Thm_GlobalTheory_ShFam_Pad_LieGen_lieW_gen
-- name    : GlobalTheory.ShFam.Pad.LieGen.lieW_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:32:29.620057+00:00
-- url     : https://prove2.me/theorems/08611ef6-9c31-59dc-b6bb-b2bc3644c9e7
-- title:
--   Lie Gen: lie W gen
-- statement:
--   The Lie Gen construction uses the lie W gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootLetterInjective.lean#L145-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootLetterInjective.lean#L145-L172

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_c9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSlopeBoundsFramesStatement
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.LieGen

theorem GlobalTheory.ShFam.Pad.LieGen.lieW_gen : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) [Fact p.Prime] (hp : p.Prime)
    (W : ValuationSubring ℂ) (hW : (p : ℂ) ∈ W.nonunits) (z : AdmAt S κ hp hW) (jc : DV.KW p →+* ℂ),
    ∃ (e : Fin (D.R.f * N) ≃ DV.Rt D.what₂.Tau N) (V : Fin (D.R.f * N) → (mdlOf z jc).Z.VDiv), ∀ l,
      (mdlOf z jc).Z.c1 ((mdlOf z jc).lieW.x l) = (if ((e l).2 : ℕ) < j then (1 : ℚ) else -1) •
        (mdlOf z jc).Z.c1 (rootOf z jc (false, e l)) + (mdlOf z jc).Z.cD (V l) := by sorry
