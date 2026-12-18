-- Prove2me | Theorems.hex_2a.hex_cc.Thm_GlobalTheory_Poinc_Sep_Assembly_mem_of_ratio
-- name    : GlobalTheory.Poinc.Sep.Assembly.mem_of_ratio
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T04:32:36.588114+00:00
-- url     : https://prove2.me/theorems/2acc64af-54f0-5104-bccf-a17157bcf3eb
-- title:
--   Assembly: mem of ratio
-- statement:
--   The Assembly construction uses the mem of ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSeparationDataDefinedOverCentreField.lean#L80-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSeparationDataDefinedOverCentreField.lean#L80-L123

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_08.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionThetaValuesAbelianPartDefinedOverStatement
import Definitions.hex_dd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerThetaCoefficientEqConstMulMonomialStatement
import Definitions.hex_52.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkElementsApproxLeadingTermQuotientsStatement
import Definitions.hex_3c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareApproxValuesAtPointOfElementsStatement
import Definitions.hex_c8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFourierTermSystemRegularTraitsGivenChartStatement
import Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModule
import Definitions.hex_8b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefMapIntOfPos
import Definitions.hex_06.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConePullOfSurjective
import Definitions.hex_23.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonomialTauFirstCoordsOfUnitLastCoordsStatement
import Definitions.hex_67.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosMulExtendIntLinearFormStatement
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_2d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSeparationDataDefinedOverCentreField
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.Assembly

theorem GlobalTheory.Poinc.Sep.Assembly.mem_of_ratio {K : Type} [Field K] (k₀ : Subfield K) (hk : IsAlgClosed k₀) {X R C : Type} [AddCommGroup X]
    [CommRing R] (ev₁ : R →+* K) (u : (Fin 8 → X) → C → R) (W : Matrix (Fin 8) (Fin 8) ℤ) {N : ℕ} (x : Fin N → K)
    (hx : ∀ k, x k ≠ 0) (gm' : Fin N → LinearMap.BilinForm ℤ X)
    (hu : ∀ mu c, ∃ r ∈ k₀, ev₁ (u mu c) = r * ∏ k, x k ^ qW W (gm' k) mu) {l l' : ℕ} (a : Fin l × Fin 8 → X)
    (a' : Fin l' × Fin 8 → X) (c : Fin l → C) (c' : Fin l' → C) (ha : IsUnit (∏ i, u (fun v => a (i, v)) (c i)))
    (k : Fin N) (p : ℤ) (hp : 0 < p) (hlin : ∀ k', lin W a (gm' k') - lin W a' (gm' k') = if k' = k then p else 0)
    (hr : ∃ r ∈ k₀, ev₁ (∏ i, u (fun v => a (i, v)) (c i)) = r * ev₁ (∏ i, u (fun v => a' (i, v)) (c' i))) :
    x k ∈ k₀ := by sorry
