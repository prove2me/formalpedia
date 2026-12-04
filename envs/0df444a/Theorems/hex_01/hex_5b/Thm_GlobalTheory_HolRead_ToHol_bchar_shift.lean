-- Prove2me | Theorems.hex_01.hex_5b.Thm_GlobalTheory_HolRead_ToHol_bchar_shift
-- name    : GlobalTheory.HolRead.ToHol.bchar_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:53:21.470862+00:00
-- url     : https://prove2.me/theorems/015b7a88-5615-5a24-ba70-645eaab8df9a
-- title:
--   To Hol: bchar shift
-- statement:
--   The To Hol construction uses the bchar shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterExpansionWeightCompat.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterExpansionWeightCompat.lean#L37-L49

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_60.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFormFrameExpansionStatement
import Definitions.hex_eb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSectionInSpanOfGapStatement
import Definitions.hex_ba.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicExpansionInDictionaryStatement
import Definitions.hex_61.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.ToHol

theorem GlobalTheory.HolRead.ToHol.bchar_shift {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ} (la : ReciprocityTheory.ChartRestriction.G.FD.Wt Ψ r) (e : Ψ → ℤ)
    (b : Frame Ψ r) (hb : b ∈ Bor Ψ r) :
    bchar la b = bchar (fun τ i => la τ i - e τ) b * ∏ τ, (mat b τ).det ^ e τ := by sorry
