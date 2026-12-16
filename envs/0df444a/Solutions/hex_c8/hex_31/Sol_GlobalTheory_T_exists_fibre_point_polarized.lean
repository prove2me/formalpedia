-- Prove2me | solution 1 for GlobalTheory.T.exists_fibre_point_polarized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:03:17.137055+00:00
-- url     : https://prove2.me/submissions/68c74caa-9a55-4ea9-b2a3-255dd4aa659d

import Mathlib
import Definitions.hex_c8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibrePointPolarized
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_7a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibrePointPolarizedStatement
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_bf.hex_15.Thm_GlobalTheory_SiegDescend_exists_point_over_subfield
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g n : ℕ) (F : SFam g n (zetaAway n)) (y : Sp ℂ ⟶ F.X) (P₁ : Out.PolAV (Sp ℂ)) (α : P₁.A.left ⟶ F.univ.A.left) (α₂ : (G2 P₁.A).left ⟶ (G2 F.univ.A).left) (K : Type) [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (P₀ : Out.PolAV (Sp K)) (φ₀ : P₁.A.left ⟶ P₀.A.left), 3 ≤ n → Odd n → IsGrpPullback P₁.A F.univ.A y α → IsSquare α α₂ → LBIso (abelian₂ P₁.A P₁.L) (F.univ.P.pull α₂) → IsPolFibre ι P₀ P₁ φ₀ → ∃ y₀ : Sp K ⟶ F.X, spMap ι ≫ y₀ = y := by
  first | exact @GlobalTheory.SiegDescend.exists_point_over_subfield | exact GlobalTheory.SiegDescend.exists_point_over_subfield | (intros; apply GlobalTheory.SiegDescend.exists_point_over_subfield <;> assumption)
end _root_.GlobalTheory.T
