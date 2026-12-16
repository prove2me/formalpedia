-- Prove2me | Theorems.hex_46.hex_8d.Thm_GlobalTheory_MChartDown_lieDown
-- name    : GlobalTheory.MChartDown.lieDown
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-11T06:46:57.090529+00:00
-- url     : https://prove2.me/theorems/468df3ac-cdb7-5923-9198-a08d1ef48cc4
-- title:
--   MChart Down: lie Down
-- statement:
--   The MChart Down construction uses the lie Down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDualNumberPointsFrame.lean#L35-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDualNumberPointsFrame.lean#L35-L66

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_5a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliFiniteSurjectiveOverGenericFamily
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_1a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDualNumberPointsFrame
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Reg GlobalTheory.FlagMod
noncomputable section
open GlobalTheory GlobalTheory.MChartDown

theorem GlobalTheory.MChartDown.lieDown : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} (Y : Model Xo c β) (Y' : Model Xo c β') (v : Y'.X ⟶ Y.X), SABMap Y'.t Y.t v → ∀ (M : MChart Y) (U' : Y'.X.Opens) (hU' : IsAffineOpen U'), U' ≤ v ⁻¹ᵁ M.U → ∃ (k : ℕ) (v₀ : Fin k → (Sp (DualNumber Γ(Y'.X, U')) ⟶ Y'.t.G.left)) (ρ : 𝓞 E → Matrix (Fin k) (Fin k) Γ(Y'.X, U')), ∀ (R' : Type) [CommRing R'] (f : Γ(Y'.X, U') →+* R') (t' : SAB H (Sp R')) (m : SABMap t' Y'.t (spMap f ≫ hU'.fromSpec)), ∃ v' : Fin k → (epsR R' ⟶ t'.G), (∀ j, (v' j).left ≫ m.φ = spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f) ≫ v₀ j) ∧ IsLieBasis v' ∧ ∀ a j, IsLieComb (fun i => f (ρ a i j)) v' (v' j ≫ t'.act.act a) := by sorry
