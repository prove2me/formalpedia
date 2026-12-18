-- Prove2me | solution 1 for GlobalTheory.T.exists_homogeneous_form_of_overlap_ideal_pow_thickening
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:03.77222+00:00
-- url     : https://prove2.me/submissions/5bc3be82-20c4-4196-9428-89ca8746df10

import Mathlib
import Definitions.hex_97.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousFormOfOverlapIdealPowThickening
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_e7.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousFormOfOverlapIdealPowThickeningStatement
import Theorems.hex_d0.hex_b7.Thm_GlobalTheory_AnArc_exists_form
import Theorems.hex_e5.hex_41.Thm_GlobalTheory_ArcIdentity_exists_form
import Theorems.hex_b6.hex_36.Thm_GlobalTheory_CM_SelfDualDatum_exists_form
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_c7.hex_27.Thm_GlobalTheory_FormalAlg_JFrac_exists_form
import Theorems.hex_a1.hex_c2.Thm_GlobalTheory_PeriodPoint_exists_form
import Theorems.hex_19.hex_7b.Thm_GlobalTheory_PowerAdjoint_exists_form
import Theorems.hex_b8.hex_52.Thm_GlobalTheory_PullbackValuation_exists_form
import Theorems.hex_bb.hex_88.Thm_GlobalTheory_SharpObj_exists_form
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_ThetaComplement_exists_form
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_ZH_PerpTorus_exists_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R), ∀ (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left), (∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) → ∀ (n : ℕ) (C : Charts I Y β n), ∀ (e : ℕ) (i j : Fin (n + 1)) (c : Γ((Y e).left, C.D e i ⊓ C.D e j)), c ∈ towerIdeal Y e (I ^ e) _ → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ k : ℕ, ∃ F : MvPolynomial (Fin (n + 1)) R, F.IsHomogeneous (k + 2 * N) ∧ (∀ m, MvPolynomial.coeff m F ∈ I ^ e) ∧ rs (Y e).left (inf_le_left : C.D e i ⊓ C.D e j ≤ C.D e i) (C.ev e i F) = rs (Y e).left (inf_le_left : C.D e i ⊓ C.D e j ≤ C.D e i) (C.ρ e i j) ^ N * c := by
  first | exact @GlobalTheory.FormalAlg.JFrac.exists_form | exact GlobalTheory.FormalAlg.JFrac.exists_form | (intros; apply GlobalTheory.FormalAlg.JFrac.exists_form <;> assumption)
end _root_.GlobalTheory.T
