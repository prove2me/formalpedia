-- Prove2me | solution 1 for GlobalTheory.HubX.Check.eta_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:45.684196+00:00
-- url     : https://prove2.me/submissions/be346a8b-9ac6-48e5-9aae-e22ad1be5335

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TorsionExponentCondition
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open Classical
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.Check
variable {D : D7}
variable {L : SizeData₂ D} {HW : HWOf D.loc} {R : KillingConditions.RowK} {X : KillingConditions.HubData D}
namespace GlobalTheory.HubX.Check
theorem _root_.solution (h : Canon L HW R X) : (X.eta : ℝ) ≤ 2 * L.etaSz ∧ L.etaSz ≤ (X.eta : ℝ) + 1 := by
  rw [h.eta]
  have := L.etaSz_pos
  exact ⟨(Nat.floor_le this.le).trans (by linarith), (Nat.lt_floor_add_one _).le⟩
end GlobalTheory.HubX.Check
