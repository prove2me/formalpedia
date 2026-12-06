-- Prove2me | solution 1 for PositivityTheory.LocInh.inv_galBdRField_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:18:48.507195+00:00
-- url     : https://prove2.me/submissions/e9a380ea-3a59-49b6-a0ea-53b865a6c19a

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Theorems.hex_86.hex_6d.Thm_PositivityTheory_LocInh_inv_galBdRHom_congr
import Theorems.hex_c1.hex_b2.Thm_GroundTheory_PAdicHodge_galBdR_apply
import Theorems.hex_dd.hex_8b.Thm_GroundTheory_PAdicHodge_gal_smul_bdR_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace PositivityTheory.LocInh
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (τ : Gal(PadicAlgCl p/L))
    (h : ∀ x, σ x = τ x) : galBdRField σ = galBdRField τ := by
  have e : galBdR σ = galBdR τ := RingEquiv.ext fun x => by
    rw [galBdR_apply, galBdR_apply, gal_smul_bdR_def, gal_smul_bdR_def, inv_galBdRHom_congr σ τ h]
  unfold galBdRField
  rw [e]
end PositivityTheory.LocInh
