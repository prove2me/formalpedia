-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.colAt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:13:28.941316+00:00
-- url     : https://prove2.me/submissions/4102ad64-4718-40be-969a-498e3e218d16

import Mathlib
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowerEmbF
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Theorems.hex_c0.hex_f2.Thm_GlobalTheory_Mem_Col2_KerRat_comp_appOf
import Theorems.hex_1f.hex_ee.Thm_GlobalTheory_Mem_Col2_KerRat_ker_top
import Theorems.hex_45.hex_a9.Thm_GlobalTheory_Mem_Col2_KerRat_k2top_tilF
import Theorems.hex_cb.hex_d7.Thm_GlobalTheory_Mem_Col2_KerRat_sum_mid
import Theorems.hex_65.hex_c8.Thm_GlobalTheory_Mem_Col2_KerRat_colAt_mid
import Theorems.hex_60.hex_38.Thm_GlobalTheory_Mem_Col2_KerRat_colAt_last
import Theorems.hex_c7.hex_01.Thm_Formalism_L2_Col_BiPair_term_smul
import Theorems.hex_65.hex_08.Thm_Formalism_L2_Col_ClsKer_term_smul
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_10.hex_a5.Thm_GlobalTheory_TopStep_tameFr_chTh
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  (A : Amb X) {G : ChGlob X R.m} {m2 : ℕ} (u : Pr.Word)
variable (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)))
variable {u Tp} (r : Reps sel mu cst L u Tp)
variable (rho : ∀ i, (r.step i).Cl → ℂ) (rho' : ∀ i, (r.step (i + 1)).Cl → ℂ)
  (jet : ∀ i, (r.step i).Cl → (r.step (i + 1)).Cl → (Pol ℂ X.Tau (R.N i) →ₗ[ℂ] Pol ℂ X.Tau (R.N (i + 1)))) (DG : ℕ)
variable (hI : (r.chain rho rho' jet DG).Ok)
variable {b : L.β (m2 + 1)} {hY : YbHyp (R := R) sel mu cst L u m2 b} {P : LevFam X.E X.K R.r Pr.vGs}
  (hK : KerEquivC W Ch sel mu cst L A u m2 b hY P) (hF : ∀ j, (chF W sel mu L u j).Ok) (hL : L.Ok Ch sel mu cst G m2)
  (φ : MfV W Ch u)
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (H : TilOk Pr sel mu u) (b' : Idx sel mu L R.m)
    (d : XPt Pr R sel mu) :
    colAt W Ch A r rho rho' jet DG hI φ R.m b' (topPt sel mu cst u (tilF sel mu u d)) =
      (colMu W Ch sel mu cst L A u m2 b hY P hK hF hL φ).1 (toRow sel mu d) := by
  have hm := hL.hm
  have hC := cplGSD_ok (ybCpl W sel mu cst L u m2 b hY) (hF (m2 + 1) b)
  let k2 : ClsKer (cplGSD (midGSD W sel mu L u m2 b) (ybCpl W sel mu cst L u m2 b hY)) (evGSD W Ch sel mu P u) :=
    ⟨fun q d => cp2K W Ch sel mu cst (chTh W Ch sel mu cst A u m2) q.1.1 q.1.2 d, fun g g₁ q d => hK.2.2 g g₁ q.1.1 q.1.2 d⟩
  rw [colAt_last W Ch A r rho rho' jet DG hI φ hm rfl]
  refine (sum_mid (M := VV X.K (W.lamTrue u R.m)) W Ch r hL b hY hC _ (fun q => k2.k q (toRow sel mu d) ((midForm W Ch A hK hF hL φ).1 q)) (fun c h => ?_)
    fun g q => ClsKer.term_smul _ _ g q _).trans ?_
  · rw [colAt_mid W Ch A r rho rho' jet DG hI hK hF hL φ _ _ h]
    exact LinearMap.congr_fun ((ker_top W Ch A u hL _ _).trans
      (k2top_tilF hX hPr hsel hm hL.cst_ok H (tameFr_chTh W Ch sel mu cst A u m2) _ _ d)) _
  · show (k2.op hC (midForm W Ch A hK hF hL φ)).1 (toRow sel mu d) =
      ((∑ a, ((((chKerC W Ch sel mu cst L A u m2 b hY P hK).cp a).comp (hF (m2 + 1) b) _).opOf (hF m2 a) _) ∘ₗ (LinearMap.proj a))
        ((chKerC W Ch sel mu cst L A u m2 b hY P hK).kk.colTo hF m2 (startC hL u φ))).1 (toRow sel mu d)
    rw [midForm, map_sum, LinearMap.sum_apply, Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => (comp_appOf ((chKerC W Ch sel mu cst L A u m2 b hY P hK).cp a) (hF m2 a) (hF (m2 + 1) b)
      ((chKerC W Ch sel mu cst L A u m2 b hY P hK).kk.colTo hF m2 (startC hL u φ) a).1 (toRow sel mu d)).symm
end GlobalTheory.Mem.Col2.KerRat
