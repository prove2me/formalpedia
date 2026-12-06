-- Prove2me | solution 2 for GlobalTheory.CarHyp.Model.concl_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:14.065751+00:00
-- url     : https://prove2.me/submissions/daa0f6b7-0356-4043-a40c-259954da38d0

import Mathlib
import Definitions.hex_2c.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiAboveLHyp_dc34e24a8da0dec5
import Definitions.hex_79.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DualIsConjOfIsCsd_cc7e0bf2c57fe70a
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleConjOfTraceEqual
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Definitions.hex_61.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterInvariantUnderConjugation
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a8.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLocCompTrivIff_a0637ddb46c00027
import Theorems.hex_7a.hex_fd.Thm_GlobalTheory_CarHyp_Model_isRec_of_isTheRec
import Theorems.hex_7e.hex_ae.Thm_GlobalTheory_CarHyp_Model_isLocComp_contra
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CarHyp_Model_isAssoc_triv
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_15.hex_bc.Thm_GlobalTheory_LocGlobAll_Model_compat_triv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CarHyp GlobalTheory.CarHyp.Model
open GlobalTheory.TheRec
variable {E : Type} (Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {a : ℕ}
namespace GlobalTheory.CarHyp.Model
theorem _root_.solution (hL : GlobalTheory.Published.LocalLanglandsGL) {R : G E Ω →* GL (Fin 1) (Qbar l)}
    (hR : IsTheRep (CuspSub.triv E (le_refl 1)) ι R) (P : LocPrime l) (AI : LocAinf l P) (hT : Nonempty (LocTied l P AI))
    (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Pst.Induces Bw) :
    IsPstAt P Bw (R.comp (Dec (F := E) A).subtype) ∧ ∀ σ σ', (CuspSub.triv E (le_refl 1)).IsLocComp w σ →
      Nonempty (σ'.ρ.Equiv (SmGL.contra σ.ρ)) → ∀ rc, IsTheRec h rc →
        wdAt P ι Bw h hj (R.comp (Dec (F := E) A).subtype) = rc (algNorm σ') := by
  obtain ⟨p, e⟩ := hR.2 1 (isAssoc_triv Ω ι)
  obtain rfl : R = 1 := MonoidHom.ext fun g => by
    have := e g
    rw [MonoidHom.one_apply, eq_mul_inv_iff_mul_eq, one_mul, eq_comm, mul_eq_left] at this
    exact this
  obtain ⟨h1, h2⟩ := (GlobalTheory.LocGlobAll.Model.compat_triv (E := E) Ω ι).2.2.2 P AI hT w A h O Bw hj
  exact ⟨h1, fun σ σ' hσ e rc hrc => h2 σ' (isLocComp_contra hσ e) rc (isRec_of_isTheRec Ω hL hrc)⟩
end GlobalTheory.CarHyp.Model
