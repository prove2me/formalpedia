-- Prove2me | Theorems.hex_0d.hex_8c.Thm_GlobalTheory_ThK_DetProd_IsDetProdConst_le_one_of_isGeneric
-- name    : GlobalTheory.ThK.DetProd.IsDetProdConst.le_one_of_isGeneric
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:48.573824+00:00
-- url     : https://prove2.me/theorems/0d8c598c-5157-57ad-ad58-83ea66eddcac
-- title:
--   Is Det Prod Const: le one of is Generic
-- statement:
--   The Is Det Prod Const construction uses the le one of is Generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericGlLocalComponentExponentLeOne.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericGlLocalComponentExponentLeOne.lean#L34-L41

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_df.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSubquotientPrincipalSeries
import Definitions.hex_1c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGlLocalComponentExponentLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DetProd
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ThK.DetProd.IsDetProdConst.le_one_of_isGeneric (H : GlobalTheory.Published.GenericityGL) {ψ : AddChar k Circle} (hc : Continuous ψ)
    (h1 : ψ ≠ 1) {n x x' : ℕ} {χ₁ χ₂ : kˣ →* ℂˣ} (h₁ : IsSmoothChar χ₁) (h₂ : IsSmoothChar χ₂) {V : Type}
    [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) k) V} (h : IsDetProdConst x x' χ₁ χ₂ π)
    (hg : GlobalTheory.Whittaker.IsGeneric ψ π) : x ≤ 1 ∧ x' ≤ 1 := by sorry
