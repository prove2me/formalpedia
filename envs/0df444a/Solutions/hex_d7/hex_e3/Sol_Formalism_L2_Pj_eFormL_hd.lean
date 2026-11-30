-- Prove2me | solution 1 for Formalism.L2.Pj.eFormL_hd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:47:30.514939+00:00
-- url     : https://prove2.me/submissions/15da0810-d405-426c-b356-31323c179459

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
import Theorems.hex_17.hex_d1.Thm_P2M_Formalism_L2_Pj_hdL___d6251e0baf55
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_47.hex_db.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la}
variable (hs : ∀ ζ, SecPt ζ (y ζ))
namespace Formalism.L2.Pj
theorem _root_.solution (F : X.Forms) {β : Idx D j G.N →₀ ℕ} (hβ : β ≠ 0) : hdL hs β (eFormL hs F) = 0 := by
  unfold eFormL
  rw [hdL_ι]
  have : hasse (xplus X E hM) la G.w β
      (algebraMap (Rp (xplus X E hM) la G.N) (Lc (xplus X E hM) la G.w) (emb (xplus X E hM) la G.N F)) =
      algebraMap (Rp (xplus X E hM) la G.N) (Lc (xplus X E hM) la G.w)
        (hasseRp (xplus X E hM) la G.N β (emb (xplus X E hM) la G.N F)) :=
    Tay.loc_co (Submonoid.powers (sec (xplus X E hM) la G.w 0)) (Lc (xplus X E hM) la G.w)
      (tayRp (xplus X E hM) la G.N) (tayRp_isTay _ _ _) β _
  have h0 : hasseRp (xplus X E hM) la G.N β (emb (xplus X E hM) la G.N F) = 0 := hasseRp_emb _ _ hβ _
  rw [this, h0, map_zero, map_zero]
end Formalism.L2.Pj
