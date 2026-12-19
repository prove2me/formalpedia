-- Prove2me | solution 1 for UpperTheory.GalN.V.Wit.read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T17:54:21.394835+00:00
-- url     : https://prove2.me/submissions/22ab16fd-d01f-41c1-bab5-ce0660d8f759

import Definitions.hex_ad.hex_39.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_AdmissibleRankThreeStrengthen
import Definitions.hex_fa.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_LocDefs
import Definitions.hex_08.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_CharpolyConjGlAlt
import Definitions.hex_be.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_IsRootCharpolySmul
import Definitions.hex_cb.hex_89.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_CharpolyRootPow
import Definitions.hex_58.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Wdown
import Definitions.hex_83.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_CharpolyConjugation_Wread
import Definitions.hex_e2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsAlgChar
import Definitions.hex_08.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LevelIso
import Definitions.hex_20.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SymmetricCubeIrreducible
import Definitions.hex_27.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_WitApi
import Theorems.hex_63.hex_7b.Thm_UpperTheory_GalN_V_AutCsd0_pol
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8d.hex_6c.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_pol
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_75.hex_8b.Thm_UpperTheory_GalN_V_L_wread
import Theorems.hex_93.hex_9d.Thm_UpperTheory_GalN_V_WDN_awV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.CuspRep GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
  {ι : Qbar l ≃+* ℂ} {r r' : G F Ω →* GL (Fin n) (Qbar l)}
variable [IsAlgClosure F Ω]
namespace UpperTheory.GalN.V
namespace Wit
theorem _root_.solution [IsCMField F] (_P : Hypotheses₂) {π : CuspSub F n} (_hreg : (CG.mk π).IsRegAlg) (_hatt : AttC ι r π) (hc : Continuous r)
    (hW : Wit ι r) {w : HeightOneSpectrum (𝓞 F)} {A : ValuationSubring Ω} {h : IsPlaceOver A w} (hl : ((l : ℕ) : 𝓞 F) ∉ w.asIdeal)
    (hf : (r '' (Ine (F := F) A : Set (G F Ω))).Finite) {rc : IrrGL (w.adicCompletion F) → WD h} (_hrc : IsRec h rc)
    {σ : SmIrr (GL (Fin n) (w.adicCompletion F))} (_hσ : π.IsLocComp w σ) (k : WDN ι r (rc (algNorm σ))) :
    IsWDOf ι r (rc (algNorm σ)) :=
  L.wread F Ω l n r ι w A h hl _ hc hW hf (k.awV hl).pol (k.awV hl).n0
end Wit
end UpperTheory.GalN.V
