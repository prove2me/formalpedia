-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.typings_compared
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:09:05.430478+00:00
-- url     : https://prove2.me/submissions/57a5f61d-8555-488b-9e89-1c8610c680e0

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_ea.hex_e9.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_modelAtSt_place_iff
import Theorems.hex_9b.hex_9d.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_modelAt_iff_uniform
import Theorems.hex_ce.hex_fb.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_modelAt_of_modelAtSt
import Theorems.hex_c4.hex_2c.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_ModelAtAll_core
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_unifAtIntLaSt_iff
import Theorems.hex_89.hex_32.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_of_statement
import Theorems.hex_7e.hex_b3.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_typings_iff
import Theorems.hex_ae.hex_5f.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_typings_iff_full
import Theorems.hex_dd.hex_f4.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_typings_iff_unifAt
import Theorems.hex_1a.hex_64.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_statement_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ModelAtPrimeToLevel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.UniformizationClosedSplit
open scoped CategoryTheory.Obj
namespace GlobalTheory.Proof.ModelAtPrimeToLevel
theorem _root_.solution :
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
      (Xo : Moduli Dw l) (c : Coeff l) (la : HeightOneSpectrum (𝓞 c.F)), ModelAtSt Xo c la ↔
        ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e →
          ∃ (O : Type) (_ : CommRing O) (β : O →+* c.F) (b : O →+* T.V) (Y : Model Xo c β),
            (∀ x : O, algebraMap T.V T.Fr (b x) = io (β x)) ∧ Y.N3 ∧ PushInvertible Y.t.G Y.t.PP.L) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
      (Xo : Moduli Dw l) (c : Coeff l), ModelAt Xo c ↔ ∀ la : HeightOneSpectrum (𝓞 c.F), PrimeToLevel c la →
        ∃ (O : Type) (_ : CommRing O) (β : O →+* c.F) (Y : Model Xo c β), Y.N3 ∧
          ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e →
            ∃ b : O →+* T.V, (algebraMap T.V T.Fr).comp b = io.comp β) ∧
    (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
      (Xo : Moduli Dw l) (c : Coeff l),
        (∀ la : HeightOneSpectrum (𝓞 c.F), PrimeToLevel c la → ModelAtSt Xo c la) → ModelAt Xo c) ∧
    (PullbackSections.UnifAtIntLaSt ↔ ∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j →
      ∀ la : HeightOneSpectrum (𝓞 T.Q.c.F), PrimeToLevel T.Q.c la →
        ∀ (Tc : CDVR) (io : T.Q.c.F →+* Tc.Fr) (e : ℕ), OverLa la Tc.V io e → Tc.FinRes →
          ∀ (y : IntFr (T.Q.Xo j) T.Q.c Tc io) (I : IntData (T.Q.Xo j) T.Q.c Tc io y.1),
            ClosedSplit Tc I.G → HasUnif Tc I.G) ∧
    ((ModelAtAll ∧ PullbackSections.UnifAtIntLaSt) ↔ ∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j →
      (ModelAtPush (T.Q.Xo j) T.Q.c ∧ ModelOverLevelPush (T.Q.Xo j) T.Q.c) ∧ UnifAtFin (T.Q.Xo j) T.Q.c) ∧
    ((ModelAtCore ∧ PullbackSections.UnifAtIntLaSt) ↔ ∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j →
      ModelAt (T.Q.Xo j) T.Q.c ∧ UnifOfModel (T.Q.Xo j) T.Q.c) ∧
    ((ModelAtCore ∧ PullbackSections.UnifAtIntLaSt) ↔ ∀ (D : D7) (T : Top D), LawsP T → ∀ j : ℕ, InR D j →
      ModelAt (T.Q.Xo j) T.Q.c ∧ UnifAt (T.Q.Xo j) T.Q.c) ∧
    (ModelAtAll ∧ PullbackSections.UnifAtIntLaSt → ModelAtCore ∧ PullbackSections.UnifAtIntLaSt) ∧
    (Statement → ModelAtCore ∧ PullbackSections.UnifAtIntLaSt) ∧
    (Statement ↔ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H),
      1 ≤ Dw.p + Dw.q → ∀ (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), ModelAt Xo c) :=
  ⟨fun _ _ _ _ _ _ _ Xo c la => modelAtSt_place_iff Xo c la, fun _ _ _ _ _ _ _ Xo c => modelAt_iff_uniform Xo c,
    fun _ _ _ _ _ _ _ _ _ => modelAt_of_modelAtSt, unifAtIntLaSt_iff, typings_iff, typings_iff_full,
    typings_iff_unifAt, fun h => ⟨h.1.core, h.2⟩, of_statement, statement_iff⟩
end GlobalTheory.Proof.ModelAtPrimeToLevel
