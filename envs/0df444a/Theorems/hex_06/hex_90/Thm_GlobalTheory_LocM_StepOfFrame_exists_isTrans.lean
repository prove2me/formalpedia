-- Prove2me | Theorems.hex_06.hex_90.Thm_GlobalTheory_LocM_StepOfFrame_exists_isTrans
-- name    : GlobalTheory.LocM.StepOfFrame.exists_isTrans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:25:18.382291+00:00
-- url     : https://prove2.me/theorems/06908147-994a-5762-8f7e-6d82952a36a9
-- title:
--   Step Of Frame: exists is Trans
-- statement:
--   The Step Of Frame construction uses the exists is Trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AllStepsHoldOfHasDR.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AllStepsHoldOfHasDR.lean#L85-L92

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_11.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvLinearCombinationStatement
import Definitions.hex_4d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueTangentOfValuesStatement
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChangeStatement
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AllStepsHoldOfHasDR
import Theorems.hex_61.hex_44.Thm_GlobalTheory_LocM_exists_isTrans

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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.LieMet GlobalTheory.LocM.FrameBC GlobalTheory.LocM.MapComp GlobalTheory.LocM.CommonMod
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepOfFrame
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
  {i₀ : Idx H p}

theorem GlobalTheory.LocM.StepOfFrame.exists_isTrans {Z' Z : Mdl Y i₀} {f : Z'.X ⟶ Z.X} (hf : IsMap Z' Z f) (x : Z'.X) :
    ∃ (τ : (Y Z'.i).X ⟶ (Y Z.i).X) (mu : SABMap (Y Z'.i).t (Y Z.i).t τ), LocM.IsTrans Z.i Z'.i τ mu := by sorry
