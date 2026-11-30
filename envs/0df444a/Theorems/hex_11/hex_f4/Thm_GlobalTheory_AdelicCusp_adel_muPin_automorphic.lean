-- Prove2me | Theorems.hex_11.hex_f4.Thm_GlobalTheory_AdelicCusp_adel_muPin_automorphic
-- name    : GlobalTheory.AdelicCusp.adel_muPin_automorphic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:23:56.82167+00:00
-- url     : https://prove2.me/theorems/11f4bf64-bc85-5464-b981-615f7c73da97
-- title:
--   Adelic Cusp: adel mu Pin automorphic
-- statement:
--   The Adelic Cusp construction uses the adel mu Pin automorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AdelicCuspFormAutomorphicBoundedSquareIntegrable.lean#L16-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AdelicCuspFormAutomorphicBoundedSquareIntegrable.lean#L16-L97

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_e0.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadProofs
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_a9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFinPartMat
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_LocClauseOfUnifPlaces
import Definitions.hex_d2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicCuspFormAutomorphicBoundedSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.AdelicCusp

theorem GlobalTheory.AdelicCusp.adel_muPin_automorphic {D : D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Comp : Type}
    {V : HSp D} {X : Comp → Data E r} {dict : GA D V → Σ k, Frame (X k).Ψ r} {Kf : Subgroup (GA D V)}
    {th : ∀ c, (X c).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {hr : V.rank = r}
    (hd : DictIsUnif V dict Kf th hr) (hloc : GlobalTheory.DictLocTest.LocClause V dict) {mu : GA D V → ℂ}
    (hmu : MuUnit V dict mu) (hmc : Continuous mu) {c : Comp → ℂ} (hc : CUnit c) (s : ℂ)
    (la : ∀ k, Wt (X k).Ψ r) (P : FDSec X) (hPc : ∀ k, ContinuousOn (P k) (X k).dom)
    (hΓ : ∀ k, ∀ γ ∈ (X k).Γ, ∀ x ∈ (X k).dom, P k (lact γ x) = P k x) (hfin : supE X la P ≠ ⊤)
    (φ : GA D V → ℂ) (hφ : ∀ g, φ g = s * (c (dict g).1 * mu g * P (dict g).1 (dict g).2)) :
    (∀ γ ∈ GQ V, ∀ g, φ (γ * g) = φ g) ∧ (∀ k ∈ Kf, ∀ g, φ (g * k) = mu k * φ g) ∧ Continuous φ ∧
      (∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) ∧ MemLp (onQ V φ) 2 (muQ1 V) := by sorry
