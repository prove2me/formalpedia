-- Prove2me | solution 1 for GlobalTheory.BotMatch.exists_pure_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:13:29.410326+00:00
-- url     : https://prove2.me/submissions/81b8cbf2-2ff7-4961-a5e2-e737b07515ca

import Mathlib
import Definitions.hex_4b.hex_a7.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotPure
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelArchimedeanExponent
import Definitions.hex_a6.hex_10.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotPair
import Theorems.hex_26.hex_e3.Thm_GlobalTheory_BotMatch_localLattice_le_latticeAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c1.hex_0f.Thm_GlobalTheory_BotMatch_exists_pure
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_6e.hex_82.Thm_GlobalTheory_DualPairCompare_exists_co
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f6.hex_cf.Thm_GlobalTheory_ThetaTransform_symplO_eq_symp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.Grid (sgn)
noncomputable section
open GlobalTheory GlobalTheory.BotMatch
open GlobalTheory.LatVac (liftV)
open GlobalTheory.RealDict.FockMap
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.BotMatch
theorem _root_.solution (ε : Bool) (M X : HSp D) {k : ℕ} (hk : k = X.rank) {Xs : Spc D.host.F D.host.E M.rank}
    {Ws : Spc D.host.F D.host.E k} (Mo : Model D.sp.cm.sig Xs Ws) (hJ : Xs.J = GlobalTheory.RealDict.sgE (D := D) ε • M.gram)
    (hJW : Ws.J = D.host.xi0 • (X.gramᵀ).submatrix (finCongr hk) (finCongr hk))
    {ΛS : Submodule (𝓞 D.host.E) (Fin M.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin X.rank → D.host.E)}
    (hS : IsSelfDualC (sgn ε M) ΛS) (hT : IsSelfDualC X ΛT) {Bs : Base D.host.F D.host.E}
    (hψ : IsStdChar D Bs.ψ (-1)) (hBs : Bs.IsGood D.sp.cm.sig) {r s r' s' : ℕ}
    (hX : Xs.IsHerm D.sp.cm.sig Bs r s) (hW : Ws.IsSkew D.sp.cm.sig Bs r' s') (hM : Mo.IsGood Bs.ψ)
    (hLS : ∀ s ∈ ΛS, star s ∈ Xs.L)
    (hLT : ∀ y : Fin k → D.host.E, (fun a => y ((finCongr hk).symm a)) ∈ GlobalTheory.SkewLat.scLat D.host.AA ΛT → y ∈ Ws.L)
    {θ : InfFam D} (hθ : IsInfFam θ) {vac : WO (sgn ε M) X → ℂ} (hth : IsThetaFunO Bs.ψ (sgn ε M) X vac) (hv0 : vac ≠ 0)
    (hv : IsLatVac (heisO Bs.ψ (sgn ε M) X) (latA (S := sgn ε M) ΛS ΛT) vac)
    {ι : Type} [Fintype ι] (pl : ι → Pl D.host.F) (hpl : Function.Injective pl) (a : ι → AE D)
    (ha : ∀ i, IsSplitIdem D (a i) ∧ a i + cA D (a i) = algebraMap (AF D.host.F) (AE D) (liftV (pl i) 1))
    {η : AE D} (hη : η = ∑ i, a i) (Z : ι → Type) [∀ i, TopologicalSpace (Z i)] [∀ i, AddCommGroup (Z i)]
    (A A' : ι → Set (Matrix (Fin M.rank) (Fin k) (AE D))) (hA : ∀ i u, u ∈ A i ↔ IsHalf (a i) u)
    (hA' : ∀ i u, u ∈ A' i ↔ IsHalf (cA D (a i)) u) (co : ∀ i, Matrix (Fin M.rank) (Fin k) (AE D) → Z i)
    (hco : ∀ i u x, co i (u + x) = co i u + co i x) (hcoa : ∀ i u, co i (a i • u) = co i u)
    (hcos : ∀ i z, ∃ x, co i x = z) (I : ∀ i, ((Fin M.rank × Fin k → Fv D.host.F (pl i)) → ℂ) →ₗ[ℂ] (Z i → ℂ))
    (hI : ∀ i, IsLagrModel Mo Bs.ψ (pl i) (A i) (A' i) (co i) (I i)) {Φ f : WO (sgn ε M) X → ℂ}
    (hf : IsThetaAt Bs.ψ (symplO (sgn ε M) X) (heisO Bs.ψ (sgn ε M) X) η (latA (S := sgn ε M) ΛS ΛT) 1 vac Φ f)
    (hΦ : ∀ x, Φ x ≠ 0 → IsHalf η x)
    (φ : ∀ v : Pl D.host.F, (Fin M.rank × Fin k → Fv D.host.F v) → ℂ) (hφ : ∀ v, φ v ∈ SB _)
    (hφv : ∀ v, (∀ i, pl i ≠ v) → φ v = Mo.vac v) {κ : ℂ} (hκ : κ ≠ 0)
    (hloc : ∀ x, IsHalf η x →
      ∏ i, I i (φ (pl i)) (co i (GlobalTheory.TripleRead.ptO (sgn ε M).gram (finCongr hk) x)) = κ * Φ x) :
    ∃ f₀, f₀ ≠ 0 ∧ GlobalTheory.TripleRead.thO Mo Bs.ψ (sgn ε M).gram (finCongr hk) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₀ φ) = f := by
  subst hk
  obtain ⟨t1, -, t3, t4, -⟩ := th_laws Mo hψ hθ hJ hJW hM
  obtain ⟨co', hco'⟩ := exists_co Mo hJ hJW
  have hB : ∀ x y, sy Xs Ws x y = symplO (sgn ε M) X (mapO (sgn ε M) X x) (mapO (sgn ε M) X y) := fun x y => by
    rw [GlobalTheory.ThetaTransform.symplO_eq_symp (ξ := 1) rfl (one_smul _ _), co'.form, hco', hco']
    refine (Mo.co.form x y).trans ?_
    have h1 := (mapO (sgn ε M) X).symm_apply_apply x
    have h2 := (mapO (sgn ε M) X).symm_apply_apply y
    exact congrArg₂ (fun x y => (Mo.co.e x).1 ⬝ᵥ (Mo.co.e y).2 - (Mo.co.e y).1 ⬝ᵥ (Mo.co.e x).2) h1.symm h2.symm
  exact exists_pure (mapO (sgn ε M) X) Mo hS hT hψ hBs hX hW hM hB (localLattice_le_latticeAtPlace hLS hLT) t1 t3 ((t4 vac).1 hth) hv0 hv
    pl hpl a ha hη Z A A' hA hA' co hco hcoa hcos I hI hf hΦ φ hφ hφv hκ hloc
end GlobalTheory.BotMatch
