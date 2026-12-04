-- Prove2me | solution 1 for GlobalTheory.Published.DepthZeroModel.data_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:23.711179+00:00
-- url     : https://prove2.me/submissions/520223c5-fbce-4bac-8c75-10a54374605c

import Mathlib
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_11.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsEigenvalueGLOneEqCuspidalLabelGen_dec3bbb779c6c330
import Definitions.hex_13.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__TauOneCharacter_88bac91904664109
import Theorems.hex_23.hex_11.Thm_GlobalTheory_Published_DepthZeroModel_exists_label
import Theorems.hex_e3.hex_39.Thm_GlobalTheory_Published_DepthZeroModel_inflates_one
import Theorems.hex_d4.hex_21.Thm_GlobalTheory_Published_DepthZeroModel_exists_char
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_HeckeGal_IsLAdicOf_pow_eq_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d9.hex_9c.Thm_GlobalTheory_Published_GreenModel_exists_pre
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_78.hex_cb.Thm_P2M_GlobalTheory_Published_GreenModel_gen_prim__b472fa999d36
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DepthZeroModel
open GlobalTheory.SerSys.TameGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {g : ℕ} [Fact g.Prime]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.Published.DepthZeroModel
theorem _root_.solution (p : Nat.Primes) : haveI : Fact p.1.Prime := ⟨p.2⟩
    ∃ (w : HeightOneSpectrum (𝓞 ℚ)) (A : ValuationSubring (AlgebraicClosure ℚ)) (_ : IsPlaceOver A w)
      (i : ℚ_[p.1] ≃+* w.adicCompletion ℚ), Continuous i ∧ ∀ (L : LabelDatum p.1) (θ : (ZMod p.1)ˣ →* ℂˣ),
      ∃ (σ : GlobalTheory.SmGL.IrrRep (GL (Fin 1) (w.adicCompletion ℚ))) (P : (ZMod p.1)[X]), (cls σ).IsCusp ∧
        IsCuspOf L P (tauOne θ).character ∧
        Inflates (σ.ρ.comp (Matrix.GeneralLinearGroup.map i.toRingHom)) (tauOne θ) := by
  obtain ⟨w, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective p
  have : Fact (Rat.HeightOneSpectrum.primesEquiv w).1.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv w).2⟩
  obtain ⟨A, hA⟩ := exists_isPlaceOver (AlgebraicClosure ℚ) w
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv w
  refine ⟨w, A, hA, e.symm.toAlgEquiv.toRingEquiv, e.symm.continuous, fun L θ => ?_⟩
  obtain ⟨χ, hχ, hθ⟩ := exists_char e.symm.toAlgEquiv.toRingEquiv e.continuous θ
  obtain ⟨b, hb, hb'⟩ := GlobalTheory.Published.GreenModel.exists_pre (GlobalTheory.Published.GreenModel.gen_prim' L).pow_eq_one
  obtain ⟨P, hP, -⟩ := exists_label L θ (Units.mk0 b hb) hb'
  exact ⟨_, P, IrrGL.isCusp_ofChar χ hχ, hP, inflates_one _ θ χ hχ hθ⟩
end GlobalTheory.Published.DepthZeroModel
