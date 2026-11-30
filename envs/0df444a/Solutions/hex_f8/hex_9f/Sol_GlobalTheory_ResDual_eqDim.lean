-- Prove2me | solution 1 for GlobalTheory.ResDual.eqDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:07:44.207399+00:00
-- url     : https://prove2.me/submissions/d1f0ebfe-c13b-4f4c-8f91-17957a9d0785

import Mathlib
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityFiniteDiscreteModulesStatement
import Definitions.hex_09.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDualBlochKatoOfOrthogonalResidualStatement
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBlochKatoLatticeDualOrthogonalStatement
import Definitions.hex_d0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBaseChangeCoefficientFieldStatement
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetupStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_6a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerFinrankEqDual
import Theorems.hex_d1.hex_66.Thm_GlobalTheory_ResDual_card_eq
import Theorems.hex_bc.hex_bd.Thm_GlobalTheory_ResDual_finrank_eq_of_card_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_2f.Thm_GlobalTheory_T_residualSelmer_baseChange_coefficientField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
open GlobalTheory GlobalTheory.ResDual
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.ResDual
theorem _root_.solution : Cheb → PoitouTateTotallyComplex → CohDimTwo → TameLocal → LocalFiniteness → LocalTateDuality → LocalEulerChar → GlobalFiniteness → GlobalEulerChar → UnramifiedOrthogonality → Gen.ArchimedeanSignatureMatching → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → EqDim bkP i s := by
  intro _ hPT _ _ hLF hLD hLE hGF hGE _ h4 D N X bkP i s h K _ _ _ _ hK ρ hρ
  letI : TopologicalSpace (IsLocalRing.ResidueField (X.O0 i)) := ⊥
  haveI : DiscreteTopology (IsLocalRing.ResidueField (X.O0 i)) := ⟨rfl⟩
  obtain ⟨f1, f2, e⟩ := card_eq hPT hLF hLD hLE hGF hGE h4 bkP i s h ρ hρ
  have := X.twistBaseCoefficientRing_residueField_finite i
  have hres : IsRes i (IsLocalRing.ResidueField (X.O0 i)) := fun x hx => (IsLocalRing.residue_eq_zero_iff _).2 hx
  have hsurj : Function.Surjective (algebraMap (X.O0 i) (IsLocalRing.ResidueField (X.O0 i))) :=
    IsLocalRing.residue_surjective
  obtain ⟨a1, a2⟩ := GlobalTheory.T.residualSelmer_baseChange_coefficientField D N X bkP i (Tgl i s) _ K hres hsurj hK ∅ Module.Finite.of_finite
  obtain ⟨b1, b2⟩ := GlobalTheory.T.residualSelmer_baseChange_coefficientField D N X bkP i ρ _ K hres hsurj hK ∅ Module.Finite.of_finite
  refine ⟨a1, b1, ?_⟩
  rw [a2, b2]
  exact finrank_eq_of_card_eq f1 f2 e
end GlobalTheory.ResDual
