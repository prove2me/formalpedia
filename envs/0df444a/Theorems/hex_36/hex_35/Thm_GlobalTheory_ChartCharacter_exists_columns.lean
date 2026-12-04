-- Prove2me | Theorems.hex_36.hex_35.Thm_GlobalTheory_ChartCharacter_exists_columns
-- name    : GlobalTheory.ChartCharacter.exists_columns
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:34.82272+00:00
-- url     : https://prove2.me/theorems/3635232e-2fe3-5d74-aed8-08a16cea44f6
-- title:
--   Chart Character: exists columns
-- statement:
--   The Chart Character construction uses the exists columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCharactersBoundedMinorsOfHodgeTateChartBou.lean#L130-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCharactersBoundedMinorsOfHodgeTateChartBou.lean#L130-L165

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_27.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_FormalGroupLawPointMaps
import Definitions.hex_8f.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExpLaw
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharAtOfMultiplicativeSeries
import Definitions.hex_2a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLeadingMinorsGeOfLeRank
import Definitions.hex_03.hex_27.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNnrealValuationOfAddValuation
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotIsUnitNatCastOfIsLocalHom
import Definitions.hex_18.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsUniversalChartOfFormalGroupChart
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EvSelfTwo
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_50.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorsOfHodgeTateChartBou
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartCharacter

theorem GlobalTheory.ChartCharacter.exists_columns {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
    (hv : v.Integers O) {T : Type} [Fintype T] [DecidableEq T] {r : T → ℕ} (Has : ((Σ t, Fin (r t)) → O) → Prop)
    (h0 : Has 0) (hadd : ∀ z z', Has z → Has z' → Has (z + z')) {N : Type} (f : N → (Σ t, Fin (r t)) → O)
    (hf : ∀ i t, Has fun l => (if t = l.1 then 1 else 0) * f i l) {c : O} (hc : c ≠ 0)
    (hspan : ∀ t (x : Fin (r t) → O), c • x ∈ Submodule.span O (Set.range fun i a => f i ⟨t, a⟩))
    (n : ℕ) (col : ∀ t, Fin (r t) → Fin n) (hcol : ∀ t, Function.Injective (col t)) :
    ∃ y : (Σ t, Fin (r t)) × Fin n → O, (∀ b, Has fun l => y (l, b)) ∧ ∀ t (s : Fin (r t)),
      v (algebraMap O C c) ^ (s.val + 1) ≤ v (algebraMap O C (Matrix.of fun a i : Fin (s.val + 1) =>
        y (⟨t, Fin.castLE s.isLt a⟩, col t (Fin.castLE s.isLt i))).det) := by sorry
