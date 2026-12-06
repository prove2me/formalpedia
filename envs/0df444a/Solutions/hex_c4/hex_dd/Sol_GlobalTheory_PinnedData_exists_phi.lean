-- Prove2me | solution 1 for GlobalTheory.PinnedData.exists_phi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:32.870773+00:00
-- url     : https://prove2.me/submissions/1a29de07-4a2a-420e-8223-de39661588f5

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_10.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFirstOfSecond
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_a2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisGe
import Definitions.hex_c2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoeffExtRationalFormsValuesFieldStatement
import Definitions.hex_f2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelAtEachIndexStatement
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCoefficientCompatibilityStatement
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawOfSquaresSelfDualSplitLatticeStatement
import Definitions.hex_5c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarmonicCoefficientMapAtWeightsStatement
import Definitions.hex_5e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNumberFieldHeckeCharacterSqrtNormValuesStatement
import Definitions.hex_9c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjPrincipalFractionalIntegralIdempotentSumStatement
import Definitions.hex_03.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualVectorPairsIntegralFrameColumnsStatement
import Definitions.hex_a7.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InverseSelfDualFrameStandardSpaceIntegralStatement
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Theorems.hex_15.hex_e9.Thm_GlobalTheory_PinnedData_exists_datum
import Theorems.hex_2f.hex_87.Thm_GlobalTheory_PinnedData_exists_omega_field
import Theorems.hex_98.hex_66.Thm_GlobalTheory_PinnedData_omega_congr
import Theorems.hex_0c.hex_0e.Thm_GlobalTheory_PinnedData_redM_uMat
import Theorems.hex_bf.hex_95.Thm_GlobalTheory_PinnedData_rowP_int
import Theorems.hex_a4.hex_1d.Thm_GlobalTheory_T_inverse_selfDual_frame_standard_space_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PinnedData
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
set_option maxHeartbeats 1000000
theorem solution {F : Face D A} (hR : R.Char F) (hV : VStd D i) (t : T0) {La : Type} [AddCommGroup La]
    [Module (𝓞 D.host.E) La] (ι : La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)) (hι : LatEmb (Wc D i) ι) :
    ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ ∀ M' : IntermediateField ℚ ℂ, M ≤ M' →
      (∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) →
      ∀ J : Ideal (𝓞 D.host.E),
        (∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → ∀ c ∈ J, ∃ c' ∈ PP.asIdeal, (c' : D.host.E) = D.sp.cm.sig (c : D.host.E)) →
        ∃ φ : (Fin (Vc D i).rank → La ⧸ (J • ⊤ : Submodule (𝓞 D.host.E) La)) → M',
          PhiIs R i M'.val.toRingHom t ι (J • ⊤) φ := by
  obtain ⟨M, hM, hv⟩ := exists_omega_field R.Pg (R.Q t)
  refine ⟨M, hM, fun M' hle hP J hJ => ?_⟩
  obtain ⟨-, e, he, -⟩ := hR.thP.vP i t
  have hβ := GlobalTheory.T.inverse_selfDual_frame_standard_space_integral D i _ _ hV (hR.lev.βV i)
  have hi : ∀ x a, rowP (Wc D i) (R.βW i) e (ι x) a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := fun x a =>
    rowP_int _ _ _ (hR.lev.βW i) e _ he (fun PP h => hP PP (by simpa using h)) _
      (hι.2.le (LinearMap.mem_range_self ι x)) a
  refine ⟨fun q => ⟨_, hle (hv (Wc D i).rank (R.xiR t) (-1) fun PP => redM PP
    (FWT.uMat (Vc D i) (Wc D i) (R.βV i) (R.βW i) e fun b => ι (q b).out))⟩, e, he, fun x =>
    ⟨(redM_uMat (Vc D i) (Wc D i) hV.1 _ hβ (R.βW i) e (fun b => ι (x b)) fun b a => hi (x b) a).1, ?_⟩⟩
  exact omega_congr _ _ _ _ _ _ _ fun PP hPP => exists_datum (Vc D i) (Wc D i) hV.1 _ hβ (R.βW i) e ι hi J PP (hJ PP hPP) x _
    fun b => (Submodule.Quotient.eq _).1 (Quotient.out_eq _)
