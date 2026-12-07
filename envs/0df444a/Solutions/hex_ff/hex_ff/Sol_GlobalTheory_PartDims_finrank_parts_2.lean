-- Prove2me | solution 2 for GlobalTheory.PartDims.finrank_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:19:20.983997+00:00
-- url     : https://prove2.me/submissions/46ab4bbf-64f4-4db2-b166-5b5fb557cb7f

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameterStatement
import Definitions.hex_51.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquivStatement
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemOfCoeffRealStatement
import Definitions.hex_8b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPolynomialDegreeLeRankStatement
import Definitions.hex_0a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPolynomialCoefficientsEqStatement
import Definitions.hex_25.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormsEqKilledByGroupAlgebraStatement
import Definitions.hex_f5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeHeckeKilledCorrespondMatchingIsoStatement
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevelsStatement
import Definitions.hex_2f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugateStatement
import Definitions.hex_67.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqualStatement
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicitiesStatement
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrameStatement
import Definitions.hex_30.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometryStatement
import Definitions.hex_0c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicIsometryMatchingFramesStatement
import Definitions.hex_5d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMulRight
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignAtBasePlaceEqEmbedding
import Theorems.hex_2c.hex_27.Thm_GlobalTheory_PartDims_finrank_comap
import Theorems.hex_de.hex_aa.Thm_GlobalTheory_PartDims_goodPart_le_flag
import Theorems.hex_f0.hex_3f.Thm_GlobalTheory_PartDims_gaL_star
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_PartDims_exists_conjModel
import Theorems.hex_62.hex_19.Thm_GlobalTheory_PartDims_sign_at_base_place_eq_embedding
import Theorems.hex_36.hex_63.Thm_GlobalTheory_PartDims_part_conj_eq
import Theorems.hex_7a.hex_67.Thm_GlobalTheory_PartDims_finrank_eq_of_multEq
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_PartDims_star_levChi
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_f3.hex_e8.Thm_Formalism_IndefR_Mult_dualPar_dualPar
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_29.hex_28.Thm_GlobalTheory_ConjDS_exists_conjModel
import Theorems.hex_04.hex_7b.Thm_GlobalTheory_T_conjugate_models_multiplicity_equal
import Theorems.hex_0b.hex_38.Thm_GlobalTheory_T_star_idemOf_coeff_eq_self
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.PartDims
theorem _root_.solution {s : ℕ} (hs : A.fam.Ok s) (h : R.Char F) (hX : GoodStable A.X) (hD : CuspDecomp D) (hM : MultEq R)
    (b : Bool) (i : Fin D.R.m) (p : A.fam.base.Ix) :
    Module.finrank ℂ (R.Wat i (sg0 D A) (R.levL F b (sg0 D A)) ⊓
      hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polW (A := A) p.1) :
        Submodule ℂ (MMap (R.MW i (sg0 D A)))) =
    Module.finrank ℂ (R.EEat (R.levR F b) ⊓
      hPart (R.MY 0) (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polE (A := A) p.1) :
        Submodule ℂ (MMap (R.MY 0))) := by
  obtain ⟨M₀, c, hc⟩ := exists_conjModel (S' := parA (Ptw D) 0)
    (fun τ => by rw [Nat.zero_min]; exact (dualPar_dualPar _).symm) (R.MY 0)
  have hW : R.Wat i (sg0 D A) (R.levL F b (sg0 D A)) ≤ R.Wall i (sg0 D A) :=
    (goodPart_le_flag (L := R.datWp i R.triv) R.θ _ rfl rfl _ _).trans inf_le_left
  have hE : R.EEat (R.levR F b) ≤ R.EEat R.triv := goodPart_le_flag (L := R.dat0 R.triv) R.θ _ rfl rfl _ _
  have hr := GlobalTheory.T.conjugate_models_multiplicity_equal R.θ (R.MY 0) M₀ c hc (levS _ (R.βY 0) (R.dat0 (R.levR F b))) (levChi _ (R.βY 0) (R.dat0 (R.levR F b)))
    (levChi _ (R.βY 0) (R.dat0 (R.levL F b D.what₂.embLL))) R.e0 R.e0 (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q
    (RealDat.polE (A := A) p.1) (fun k hk => star_levChi b hk)
    (gaL_star (L := R.dat0 R.triv) R.eG _ rfl rfl (GlobalTheory.T.star_idemOf_coeff_eq_self D.what₂.embLL A.X hs.irr hX))
  have fE := (finrank_comap h.models.HE (U := R.EEat (R.levR F b) ⊓
      hPart (R.MY 0) (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polE (A := A) p.1))
      (inf_le_left.trans hE)).2
  have hl : R.levL F b (sg0 D A) = R.levL F b D.what₂.embLL := by rw [sign_at_base_place_eq_embedding R]
  rw [← part_conj_eq hs h i _ p hW]
  rw [hl] at hW ⊢
  have f1 : FiniteDimensional ℂ (goodPart R.θ M₀ (levS _ (R.βY 0) (R.dat0 (R.levL F b D.what₂.embLL)))
      (levChi _ (R.βY 0) (R.dat0 (R.levL F b D.what₂.embLL))) R.e0 ⊓
      hPart M₀ (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q
        (fun P => (RealDat.polE (A := A) p.1 P).map (starRingEnd ℂ)) : Submodule ℂ (MMap M₀)) :=
    Module.rank_lt_aleph0_iff.1 (lt_of_eq_of_lt hr.symm (Module.rank_lt_aleph0_iff.2 fE))
  rw [← finrank_eq_of_multEq h hD hM i M₀ _ _ f1 (finrank_comap (h.models.HW i _) (inf_le_left.trans hW)).2]
  exact congrArg Cardinal.toNat hr.symm
end GlobalTheory.PartDims
