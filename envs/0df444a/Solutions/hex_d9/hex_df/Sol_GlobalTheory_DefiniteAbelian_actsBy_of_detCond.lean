-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.actsBy_of_detCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:42:34.161788+00:00
-- url     : https://prove2.me/submissions/4daae1a8-d16d-44e5-bfa4-deef01e6ab50

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
import Theorems.hex_47.hex_0d.Thm_GlobalTheory_DetCompare_exists_splitting
import Theorems.hex_ad.hex_e6.Thm_GlobalTheory_DetCompare_hasEigenDim_iff
import Theorems.hex_bd.hex_80.Thm_GlobalTheory_DetCompare_lieMult_iff
import Theorems.hex_35.hex_f2.Thm_GlobalTheory_Diag_lieMult_iff
import Theorems.hex_85.hex_dc.Thm_GlobalTheory_TanMod_smT_zero_of
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {O : Type} [CommRing O]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {S : Scheme.{0}} {G : Over S} [GrpObj G]
    [IsCommMonObj G] (D : Datum H) (hq : D.q = 0) (a : OAct (𝓞 E) G) (t : Sp k ⟶ S) (ρ c : k) (hc : 2 * c = 1 + ρ)
    (h : DetCond D a t ρ) : ActsBy G (a.act H.w0) t c := by
  classical
  obtain ⟨_, hs⟩ := DetCompare.exists_splitting (E := E) (k := k)
  have key : ∀ z : TanMod.TanSp t G, TanMod.TanSp.act t a H.w0 z = c • z := fun z => by
    rw [← EigenSplit.sum_proj hs (TanMod.TanSp.act t a) z, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hz := EigenSplit.proj_mem hs (TanMod.TanSp.act t a) τ z
    by_cases hτ : τ H.rt = ρ
    · rw [EigenSplit.mem_eigenSub.1 hz]
      congr 1
      have e := congrArg τ H.two_weight_eq_one_add_root
      rw [map_mul, map_add, map_one, map_ofNat, hτ, ← hc] at e
      exact mul_left_cancel₀ two_ne_zero e
    · obtain ⟨_, h0⟩ := (DetCompare.hasEigenDim_iff a t τ _).1 ((DetCompare.lieMult_iff a t τ _).1 ((h τ).2 hτ))
      rw [hq, Submodule.finrank_eq_zero] at h0
      rw [h0, Submodule.mem_bot] at hz
      rw [hz, map_zero, smul_zero]
  intro v hv h0
  have h1 : (1 : Over.mk t ⟶ G).left = t ≫ η[G].left := by
    rw [Hom.one_def, Over.comp_left, Over.toUnit_left]; rfl
  exact congrArg (fun z => z.pt.left)
    (key (TanMod.TanSp.mk (Over.homMk v hv) (TanMod.smT_zero_of t _ (h0.trans h1.symm))))
end GlobalTheory.DefiniteAbelian
