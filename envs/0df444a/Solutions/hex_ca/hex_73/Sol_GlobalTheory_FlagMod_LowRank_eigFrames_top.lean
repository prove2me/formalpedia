-- Prove2me | solution 1 for GlobalTheory.FlagMod.LowRank.eigFrames_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:55.611481+00:00
-- url     : https://prove2.me/submissions/4ba40650-4b59-45e9-b0b4-018bf6bc2764

import Mathlib
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_36.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRingHomOfIsLieComb
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankEqOfExistsUniqueComb
import Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEigenProjectorRingOfIntegers
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsOpenImmersionOfSurj
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelField
import Theorems.hex_27.hex_77.Thm_GlobalTheory_FlagMod_LowRank_pm_gen
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_a7.hex_71.Thm_GlobalTheory_FlagMod_vec_mem_eigLie
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.LowRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {S : Type} [CommRing S]
variable (p : Proj β)
variable {p}
namespace GlobalTheory.FlagMod.LowRank
theorem _root_.solution (hm : ∀ σ, Dw.mult σ ≤ 1) (hc : ∀ x : Y.X, ∃ k : ECh Y p, x ∈ k.V) :
    (eigFrames p hm hc).TopEigen := by
  intro S _ _ y hy z hx k hz σ
  obtain rfl : z = y ≫ Y.j := (Category.comp_id _).symm.trans hx
  change ECh Y p at k
  have h : ⊤ ≤ (y ≫ Y.j) ⁻¹ᵁ k.M.U := (eigFrames p hm hc).inM hz hx
  ext v
  obtain ⟨cv, rfl⟩ := (vec k.M.toMChart _ h).surjective v
  refine Iff.trans ?_ ((vec_mem_eigLie _ _ h σ cv).trans (((pm_gen p k.M.toMChart σ hy h).1 cv).trans
    (k.fix_iff σ _ hz h cv))).symm
  rw [mem_initSpan]
  exact ⟨fun ⟨a, _, e⟩ => ⟨a, (vec k.M.toMChart _ h).injective
      (((eigFrames p hm hc).sum_vecAt k _ hz hx σ a).symm.trans e)⟩,
    fun ⟨a, e⟩ => ⟨a, fun j hj => absurd j.2 (not_lt.2 hj),
      ((eigFrames p hm hc).sum_vecAt k _ hz hx σ a).trans (congrArg (vec k.M.toMChart _ h) e)⟩⟩
end GlobalTheory.FlagMod.LowRank
