-- Prove2me | Theorems.hex_0d.hex_f6.Thm_GlobalTheory_Ker_VacBase_vac_base
-- name    : GlobalTheory.Ker.VacBase.vac_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:45:08.550117+00:00
-- url     : https://prove2.me/theorems/0df6a0a0-46a4-5371-906a-cdff59ea9c33
-- title:
--   Vac Base: vac base
-- statement:
--   The Vac Base construction uses the vac base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/NsmulMemHatA.lean#L77-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/NsmulMemHatA.lean#L77-L121

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_14.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatOEqHatA
import Definitions.hex_12.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NsmulMemHatA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.VacBase

theorem GlobalTheory.Ker.VacBase.vac_base : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 → ∀ (Lv : SW.Level C.X) (hn : T.rank ≤ S.rank) (M : ℕ), IdemTwo Lv.w → 0 < M → (M : 𝓞 D.host.E) ∈ Lv.𝔪 → ∀ B, C.IsB B → ∀ LT : Lt D.host.E T.rank, IsAA C.X.Λ LT → ∀ f₀, IsVacO C.ψ C.θ S T (fun _ => 1) (C.sB B) ((stdL D.host.E S.rank) : Set (Fin S.rank → D.host.E)) (LT : Set (Fin T.rank → D.host.E)) f₀ → C.IsTh f₀ ∧ f₀ ≠ 0 ∧ C.IsFock B f₀ ∧ IsLatVac (heisO C.ψ S T) (hatA S T (tens (stdL D.host.E S.rank) C.X.Λ)) f₀ ∧ ∃ Ys : Finset (WO S T), (∀ y ∈ Ys, ∃ u ∈ hatA S T (tens (stdL D.host.E S.rank) (Lv.sh C.X.Λ)), y = 2 • u) ∧ ∀ u ∈ hatA S T (tens (stdL D.host.E S.rank) (Lv.sh C.X.Λ)), ∃! y, y ∈ Ys ∧ u - y ∈ hatA S T (tens (stdL D.host.E S.rank) C.X.Λ) := by sorry
