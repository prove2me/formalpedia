-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.ValuationInjectivePi.btOrder_flat_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:41:58.902549+00:00
-- url     : https://prove2.me/submissions/a1d7d39f-25ed-4094-bf68-2425307740d1

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_38.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompatStatement
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_4c.hex_d4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatDesc
import Definitions.hex_d8.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfFlat
import Theorems.hex_0a.hex_9b.Thm_PositivityTheory_HtPt_Htat_ValuationInjectivePi_flat_inj
import Theorems.hex_45.hex_40.Thm_PositivityTheory_HtPt_Htat_ValuationInjectivePi_exists_kappa
import Theorems.hex_cb.hex_d0.Thm_PositivityTheory_HtPt_Htat_ValuationInjectivePi_btOrder_le_ext
import Theorems.hex_f9.hex_6e.Thm_PositivityTheory_HtPt_Htat_ValuationInjectivePi_ext_le_btOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.ValuationInjectivePi
namespace PositivityTheory.HtPt.Htat.ValuationInjectivePi
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left), Γ'.IsBaseChange Γ (algebraMap R R') F → Module.Flat R R' → Γ'.btOrder ⊤ = extOrder (algebraMap R R') (Γ.btOrder ⊤) := by
  intro R _ _ T _ _ Γ R' _ _ _ Γ' F hbc hflat
  obtain ⟨κ, hκ⟩ := exists_kappa (flat_inj (R := R) (R' := R'))
  exact le_antisymm (btOrder_le_ext Γ Γ' F hbc κ hκ) (ext_le_btOrder Γ Γ' F hbc κ hκ)
end PositivityTheory.HtPt.Htat.ValuationInjectivePi
