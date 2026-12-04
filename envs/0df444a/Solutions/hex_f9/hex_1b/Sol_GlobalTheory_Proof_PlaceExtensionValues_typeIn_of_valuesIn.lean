-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.typeIn_of_valuesIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:26:31.05243+00:00
-- url     : https://prove2.me/submissions/da5048f3-54c7-4d93-86ed-6a190ad6b35c

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Theorems.hex_55.hex_e2.Thm_GlobalTheory_Proof_PlaceExtensionValues_scalar_mem
import Theorems.hex_4f.hex_40.Thm_GlobalTheory_Proof_PlaceExtensionValues_isCoefExt_iff_c0BC
import Theorems.hex_36.hex_1b.Thm_GlobalTheory_Proof_PlaceExtensionValues_formFn_law
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.FWT
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T)
  {K' : Type} [Field K'] {σ' : K' →+* ℂ}
variable (c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W)
variable {R i t c'}
variable {gramR : Matrix (Fin D.sp.X'.rank) (Fin D.sp.X'.rank) D.host.E}
  {c0R : VV D.what₂.LL (fun τ => Bridge.lamRdef (Ptw D) τ) →ₛₗ[D.what₂.embLL] R.cX.coef.W}
  {c0L : ∀ i : Fin D.R.m, VsV D i D.what₂.LL →ₛₗ[D.what₂.embLL] (R.cV i).coef.W} {jL : D.what₂.LL →+* K'}
set_option maxHeartbeats 1000000
namespace GlobalTheory.Proof.PlaceExtensionValues
theorem _root_.solution (hV : R.models_HV)
    (hT : Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ) (FWT.lamV D)
      gramR c0R c0L) (hσ : σ'.comp jL = D.what₂.embLL) (hc : CoefficientBaseChange R i jL σ' (c0L i) c')
    (hne : ∃ x, formFn R i t x ≠ 0) (H : ValuesIn R i t c') : TypeIn R i t σ' ⊤ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hx
  intro k _
  obtain ⟨v, hv⟩ := H x g
  obtain ⟨u, hu⟩ := H x (Bridge.ratF (Vc D i) 1 * g * k)
  have h1 : (R.cV i).coef.ρ 1 (formFn R i t x g) = formFn R i t x g :=
    LinearMap.congr_fun (MonoidHom.map_one (R.cV i).coef.ρ) _
  have hl := hu.trans ((formFn_law hV x 1 g k).trans (congrArg (HSMul.hSMul _) (h1.trans hv.symm)))
  have hli : LinearIndependent ℂ fun j => (c0L i (bVV D.what₂.LL (FWT.lamV D i) j) : (R.cV i).W) := (hT.mapL i).2.1
  exact scalar_mem (W := (R.cV i).W) (c₀ := c0L i) (c' := c') (lam := FWT.lamV D i) hσ
    ((isCoefExt_iff_c0BC R i jL (c0L i) c').2 hc) hli (u := u) (v := v) (fun h0 => hg (hv.symm.trans h0)) hl
end GlobalTheory.Proof.PlaceExtensionValues
