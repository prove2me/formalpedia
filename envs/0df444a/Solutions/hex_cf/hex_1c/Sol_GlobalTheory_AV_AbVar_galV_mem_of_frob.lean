-- Prove2me | solution 1 for GlobalTheory.AV.AbVar.galV_mem_of_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:04:37.5147+00:00
-- url     : https://prove2.me/submissions/9ff8f84f-a35d-44ea-bf8e-bc88c236f454

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_65.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTateGaloisActionStatement
import Definitions.hex_00.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsFixedFrobeniusPowerStatement
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TlLevSurjKer
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_57.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisEquivariantIffFrobeniusCommute
import Theorems.hex_b4.hex_23.Thm_GlobalTheory_AV_AbVar_galT_mem_of_frob
import Theorems.hex_53.hex_b0.Thm_GlobalTheory_AV_AbVar_galV_tv
import Theorems.hex_e2.hex_ee.Thm_GlobalTheory_AV_AbVar_exists_smul_eq_tv
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_00.hex_02.Thm_GlobalTheory_T_frobenius_tate_galois_action
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
variable {K : Type} [Field K] [Fintype K]
local notation "Fr" K => FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K)
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.AV.AbVar
theorem _root_.solution (hl : (l : K) ≠ 0) (A : AbVar K) (W : Submodule ℚ_[l] (Vl l A))
    (hW : ∀ t ∈ W, vend l A (toEnd0 A (frob A)) t ∈ W) (σ : Gal K) (w : Vl l A) (hw : w ∈ W) :
    galV l A σ w ∈ W := by
  rw [(GlobalTheory.T.frobenius_tate_galois_action K l A).2] at hW
  let W0 : Submodule ℤ_[l] (Tl l A) := (W.restrictScalars ℤ_[l]).comap (tv l A)
  obtain ⟨c, t, hc, hct⟩ := exists_smul_eq_tv l A w
  have ht : t ∈ W0 := by
    change tv l A t ∈ W
    rw [← hct]
    exact W.smul_mem c hw
  have hσ : galT l A σ t ∈ W0 := by
    refine galT_mem_of_frob l hl A W0 (fun u hu => ?_) σ t ht
    rw [(GlobalTheory.T.frobenius_tate_galois_action K l A).1]
    change tv l A (galT l A (Fr K) u) ∈ W
    rw [← galV_tv]
    exact hW _ hu
  have h1 : c • galV l A σ w ∈ W := by
    rw [← map_smul, hct, galV_tv]
    exact hσ
  have h2 := W.smul_mem c⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
end GlobalTheory.AV.AbVar
