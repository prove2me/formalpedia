-- Prove2me | Theorems.hex_0e.hex_46.Thm_PositivityTheory_Rg_Cz_CGlue_glRel_cx
-- name    : PositivityTheory.Rg.Cz.CGlue.glRel_cx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:38:28.770871+00:00
-- url     : https://prove2.me/theorems/0e46fca7-f60f-5cca-9330-8f9b76956b22
-- title:
--   CGlue: gl Rel cx
-- statement:
--   The CGlue construction uses the gl Rel cx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CoefficientGluing/CoefGlueHolds.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CoefficientGluing/CoefGlueHolds.lean#L43-L51

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Definitions.hex_6b.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CoefficientGluing_SumFinVal
import Definitions.hex_2f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalCharacterQuantumDet
import Definitions.hex_c5.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CoefficientGluing_CoefGlueHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct Classical
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.CGlue

theorem PositivityTheory.Rg.Cz.CGlue.glRel_cx {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (π : CuspSub E a)
    (τ : E →+* ℂ) : GlRel (cx τ (lieOp π)) := by sorry
