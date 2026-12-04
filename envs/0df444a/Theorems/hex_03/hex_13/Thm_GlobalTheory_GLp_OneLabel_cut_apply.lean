-- Prove2me | Theorems.hex_03.hex_13.Thm_GlobalTheory_GLp_OneLabel_cut_apply
-- name    : GlobalTheory.GLp.OneLabel.cut_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:09:13.300447+00:00
-- url     : https://prove2.me/theorems/0313b2a2-f19b-5523-bd94-c8b916c3d0e0
-- title:
--   One Label: cut apply
-- statement:
--   The One Label construction uses the cut apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelUniqueOfIrreducible.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LabelUniqueOfIrreducible.lean#L61-L62

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_f6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariantStatement
import Definitions.hex_f6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CartanDecomposition
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.OneLabel
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {K Γ U U' : Type} [Group K] [Group Γ] [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']

theorem GlobalTheory.GLp.OneLabel.cut_apply (ρ : Representation ℂ Γ U) (e : MonoidAlgebra ℂ Γ) (he : ∀ a, e * a = a * e) (x : Γ)
    (u : LinearMap.range (ρ.asAlgebraHom e)) : (cut ρ e he x u : U) = ρ x u := by sorry
