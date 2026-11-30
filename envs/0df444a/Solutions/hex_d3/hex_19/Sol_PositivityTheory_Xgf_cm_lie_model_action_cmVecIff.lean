-- Prove2me | solution 1 for PositivityTheory.Xgf.cm_lie_model_action.cmVecIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:28.399344+00:00
-- url     : https://prove2.me/submissions/8a94c5fa-bcf0-4f31-a61e-7ada8ddce180

import Definitions.hex_e9.hex_f1.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CmPackLieProperties
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_99.hex_e2.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CmLieModelAction
import Theorems.hex_77.hex_d6.Thm_PositivityTheory_Xgf_cm_lie_model_action_lamSmul
import Theorems.hex_13.hex_f9.Thm_PositivityTheory_Xgf_cm_lie_model_action_imageIff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_5a.Thm_GlobalTheory_T_lie_model_eigenvectors_action
import Theorems.hex_a5.hex_62.Thm_PositivityTheory_Xgf_isogeny_decomposition_product
import Theorems.hex_71.hex_30.Thm_PositivityTheory_Xgf_lie_model_eigenvectors_action
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.cm_lie_model_action
open PositivityTheory.Xgf.isogeny_decomposition_product
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
  (X : CMPack Z c FU i hP)
namespace PositivityTheory.Xgf.cm_lie_model_action
theorem _root_.solution : CMVecIff X := by
  intro b τ a v
  have bridge := (GlobalTheory.T.lie_model_eigenvectors_action Xo.X X.K Xo.univ.t.G (under X.y) (Fin g → X.K) (Mm X)).1
  let uv : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → (Fin g → X.K) := fun j => ρm X (RingOfIntegers.basis E j) (lam X b a)
  have hsum : ∀ (n : ℕ) (e : Fin n ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 E)),
      ∑ k, X.β (tauE c τ (HT.dualInt E (e k))) • uv (e k) = HT.eigProj (ρm X) (X.β.comp (tauE c τ)) (lam X b a) := by
    intro n e
    rw [Equiv.sum_comp e (fun j => X.β (tauE c τ (HT.dualInt E j)) • uv j)]
    simp [HT.eigProj, uv, LinearMap.sum_apply]
  constructor
  · rintro ⟨n, e, u, hu, hc⟩
    have hu' : u = fun k => (Mm X).pt (uv (e k)) := by
      funext k
      rw [(imageIff X b _ (u k)).1 (hu k), lamSmul]
    rw [hu'] at hc
    rw [(bridge n _ _ v).1 hc, hsum]
  · rintro rfl
    let e := (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (𝓞 E))).symm
    refine ⟨_, e, fun k => (Mm X).pt (uv (e k)), fun k => ?_, ?_⟩
    · rw [imageIff, lamSmul]
    · rw [bridge, hsum]
end PositivityTheory.Xgf.cm_lie_model_action
