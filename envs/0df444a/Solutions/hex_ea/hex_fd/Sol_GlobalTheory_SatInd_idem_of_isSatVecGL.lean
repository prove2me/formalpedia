-- Prove2me | solution 1 for GlobalTheory.SatInd.idem_of_isSatVecGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:25:25.15766+00:00
-- url     : https://prove2.me/submissions/cb209712-164d-4f3c-b02b-fdc4313d48bd

import Mathlib
import Definitions.hex_c9.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableTrivChar
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvalues
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSpherical
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Theorems.hex_4e.hex_35.Thm_GlobalTheory_SatInd_isCompact_KGL
import Theorems.hex_93.hex_75.Thm_Formalism_UG_Final_GLintComm
import Theorems.hex_10.hex_61.Thm_Formalism_UG_P_finite_cosets_in_doset
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_af.hex_fb.Thm_GlobalTheory_LFun_heckeVec_dosetInd
import Theorems.hex_a3.hex_bc.Thm_GlobalTheory_LGrp_Zonal_card_ne_zero
import Theorems.hex_9c.hex_0f.Thm_GlobalTheory_LGrp_Zonal_heckeVec_dosetInd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_dd.hex_b5.Thm_GlobalTheory_SmGL_SphCompletion_KO_completion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatInd
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.WeylGL
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.SatInd
theorem _root_.solution {π : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V} (hs : IsSmooth π) {x : V}
    {B : Multiset ℂˣ} (hx : IsSatVecGL w π x B) {ϖ : w.adicCompletion E} (hu : IsUnifV E w ϖ) {j : ℕ} (hj : j ≤ n)
    {g : GL (Fin n) (w.adicCompletion E)} (hg : dosetInd ℂ (KGL w n) g = Tj ℂ n (Ov E w) ϖ j) :
    idem hs (H := KO _ (Fin n)) GlobalTheory.SplitFlip.isCompact_KO (π g x) =
      ((((P.finite_cosets_in_doset (Final.GLintComm E w n) g).toFinset.card : ℂ))⁻¹ * satEig (qV E w) n B j) • x := by
  have h := GlobalTheory.LGrp.Zonal.heckeVec_dosetInd hs isCompact_KGL (Final.GLintComm E w n) hx.2.1 g
  rw [hg, hx.2.2.2 ϖ hu j hj] at h
  rw [mul_smul, h, inv_smul_smul₀ (GlobalTheory.LGrp.Zonal.card_ne_zero (Final.GLintComm E w n) g)]
  congr 2
  exact SphCompletion.KO_completion w n
end GlobalTheory.SatInd
