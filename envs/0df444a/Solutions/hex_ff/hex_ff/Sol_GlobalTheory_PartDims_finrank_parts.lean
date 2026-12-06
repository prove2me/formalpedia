-- Prove2me | solution 1 for GlobalTheory.PartDims.finrank_parts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:02:28.126206+00:00
-- url     : https://prove2.me/submissions/b35b3f73-784a-487b-a039-cd45bacf5aba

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
import Theorems.hex_f3.hex_e8.Thm_Formalism_IndefR_Mult_dualPar_dualPar
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_PartDims_exists_conjModel
import Theorems.hex_2c.hex_27.Thm_GlobalTheory_PartDims_finrank_comap
import Theorems.hex_f0.hex_3f.Thm_GlobalTheory_PartDims_gaL_star
import Theorems.hex_de.hex_aa.Thm_GlobalTheory_PartDims_goodPart_le_flag
import Theorems.hex_d7.hex_16.Thm_GlobalTheory_PartDims_homInto_comp
import Theorems.hex_a3.hex_41.Thm_GlobalTheory_PartDims_isGoodRep_of_killed
import Theorems.hex_f9.hex_ae.Thm_GlobalTheory_PartDims_isOpen_stab
import Theorems.hex_98.hex_d8.Thm_GlobalTheory_PartDims_liftsW
import Theorems.hex_41.hex_60.Thm_GlobalTheory_PartDims_liftsY
import Theorems.hex_36.hex_63.Thm_GlobalTheory_PartDims_part_conj_eq
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_db.hex_d7.Thm_GlobalTheory_PartDims_rank_weight_component_eq
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_PartDims_rank_zeroth_component_eq
import Theorems.hex_62.hex_19.Thm_GlobalTheory_PartDims_sign_at_base_place_eq_embedding
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_PartDims_star_levChi
import Theorems.hex_04.hex_7b.Thm_GlobalTheory_T_conjugate_models_multiplicity_equal
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_T_exists_finiteAdelic_isometry_matching_frames
import Theorems.hex_96.hex_74.Thm_GlobalTheory_T_finrank_killed_eq_of_equal_multiplicities
import Theorems.hex_79.hex_b8.Thm_GlobalTheory_T_goodForms_eq_killed_by_groupAlgebra
import Theorems.hex_70.hex_65.Thm_GlobalTheory_T_hecke_compat_finite_isometry
import Theorems.hex_b9.hex_0b.Thm_GlobalTheory_T_irreducibleAdmissibleDecomposable_comp_equiv
import Theorems.hex_5d.hex_38.Thm_GlobalTheory_T_isometry_matches_parahoric_levels
import Theorems.hex_e1.hex_e2.Thm_GlobalTheory_T_levelTypeHecke_killed_correspond_matching_iso
import Theorems.hex_0b.hex_38.Thm_GlobalTheory_T_star_idemOf_coeff_eq_self
import Theorems.hex_63.hex_7c.Thm_GlobalTheory_T_typePlaces_not_pairwise_conjugate
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
namespace GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem finrank_eq_of_multEq (h : R.Char F) (hD : CuspDecomp D) (hM : MultEq R) (i : Fin D.R.m)
    (M₀ : DSModel (Yc D 0) (parA (Ptw D) 0)) (P : LevelP R.Pg D.R.r ℂ) (Sg : Pl0 → ℂ[X])
    (f1 : FiniteDimensional ℂ (goodPart R.θ M₀ (levS _ (R.βY 0) (R.dat0 P)) (levChi _ (R.βY 0) (R.dat0 P)) R.e0 ⊓
      hPart M₀ (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q Sg : Submodule ℂ (MMap M₀)))
    (f2 : FiniteDimensional ℂ (R.Wat i (sg0 D A) P ⊓
      hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q Sg :
        Submodule ℂ (MMap (R.MW i (sg0 D A))))) :
    Module.finrank ℂ (goodPart R.θ M₀ (levS _ (R.βY 0) (R.dat0 P)) (levChi _ (R.βY 0) (R.dat0 P)) R.e0 ⊓
      hPart M₀ (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q Sg : Submodule ℂ (MMap M₀)) =
    Module.finrank ℂ (R.Wat i (sg0 D A) P ⊓
      hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q Sg :
        Submodule ℂ (MMap (R.MW i (sg0 D A)))) := by
  obtain ⟨c, hc⟩ := h.lev.βY 0 (lt_of_lt_of_le two_pos D.R.two_le_m)
  obtain ⟨c', hc'⟩ := h.lev.βW i
  have hrk : (Yc D 0).rank = (Wc D i).rank := rank_zeroth_component_eq.trans (rank_weight_component_eq i).symm
  obtain ⟨j, Φ, hΦ⟩ := GlobalTheory.T.exists_finiteAdelic_isometry_matching_frames (Yc D 0) (Wc D i) (R.βY 0) (R.ΛY 0) _ (R.βW i) (R.ΛW i) _ R.Pg hrk hc hc'
    (GlobalTheory.T.typePlaces_not_pairwise_conjugate R.C.P R.Pg h.lev.Pg)
  have e1 : (goodPart R.θ M₀ (levS _ (R.βY 0) (R.dat0 P)) (levChi _ (R.βY 0) (R.dat0 P)) R.e0 ⊓
      hPart M₀ (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok A.μ0) R.pl A.q Sg : Submodule ℂ (MMap M₀)) =
      allMaps R.θ M₀ ⊓ killed (finRep M₀) (eqSet (Yc D 0) (R.βY 0) (R.dat0 R.triv) R.eG
        (RealDat.eC (A := A) D.what₂.embLL) P (A.ok A.μ0) R.pl A.q Sg) :=
    GlobalTheory.T.goodForms_eq_killed_by_groupAlgebra R.θ M₀ (R.βY 0) (R.dat0 R.triv) R.eG _ P (A.ok A.μ0) R.pl A.q Sg rfl rfl (liftsY h)
  have e2 : (R.Wat i (sg0 D A) P ⊓
      hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q Sg :
        Submodule ℂ (MMap (R.MW i (sg0 D A)))) =
      allMaps R.θ (R.MW i (sg0 D A)) ⊓ killed (finRep (R.MW i (sg0 D A))) (eqSet (Wc D i) (R.βW i) (R.datWp i R.triv) R.eG
        (RealDat.eC (A := A) (sg0 D A)) P (A.ok A.μ0) R.pl A.q Sg) :=
    GlobalTheory.T.goodForms_eq_killed_by_groupAlgebra R.θ (R.MW i (sg0 D A)) (R.βW i) (R.datWp i R.triv) R.eG _ P (A.ok A.μ0) R.pl A.q Sg rfl rfl (liftsW h i)
  have e3 : RealDat.eC (A := A) (sg0 D A) = RealDat.eC (A := A) D.what₂.embLL := by rw [sign_at_base_place_eq_embedding R]
  have hl := GlobalTheory.T.isometry_matches_parahoric_levels (Yc D 0) (Wc D i) (R.βY 0) (R.βW i) D.R.r D.R.t (r_le_Y 0) (r_le_rank_Wc i) R.Pg R.chi
    (fun _ _ => 1) j Φ hΦ
  have e4 : killed ((finRep (R.MW i (sg0 D A))).comp Φ.toMulEquiv.toMonoidHom : Representation ℂ (GfC (Yc D 0)) _)
        (eqSet (Yc D 0) (R.βY 0) (R.dat0 R.triv) R.eG (RealDat.eC (A := A) D.what₂.embLL) P (A.ok A.μ0) R.pl A.q Sg) =
      killed (finRep (R.MW i (sg0 D A))) (eqSet (Wc D i) (R.βW i) (R.datWp i R.triv) R.eG
        (RealDat.eC (A := A) D.what₂.embLL) P (A.ok A.μ0) R.pl A.q Sg) :=
    GlobalTheory.T.levelTypeHecke_killed_correspond_matching_iso (Yc D 0) (Wc D i) (R.βY 0) (R.βW i) D.R.r D.R.t (r_le_Y 0) (r_le_rank_Wc i) R.Pg R.chi (fun _ _ => 1) Φ R.eG _ P
      (A.ok A.μ0) R.pl A.q Sg _ _ hrk (fun κ => (hl κ).1) (fun κ => (hl κ).2)
      (fun P0 hP0 => GlobalTheory.T.hecke_compat_finite_isometry (Yc D 0) (Wc D i) (R.βY 0) (R.ΛY 0) _ (R.βW i) (R.ΛW i) _ R.Pg j Φ (R.pl P0) hΦ hc hc'
        ((places h hP0).1 c) ((places h hP0).2.1 c'))
  rw [e1] at f1 ⊢
  rw [e2, e3, ← e4] at f2 ⊢
  refine GlobalTheory.T.finrank_killed_eq_of_equal_multiplicities _ _ _ (finRep M₀) _ _ _ _ (hD R.θ h.models.inf _ _ M₀)
    (GlobalTheory.T.irreducibleAdmissibleDecomposable_comp_equiv _ _ _ _ _ Φ (hD R.θ h.models.inf _ _ (R.MW i (sg0 D A)))) ?_
    (fun x hx => isOpen_stab rfl rfl hx) (fun x hx => isOpen_stab rfl rfl hx) f1 f2
  intro W _ _ σ h1 h2 h3
  rw [homInto_comp]
  exact hM i M₀ j Φ hΦ W σ h1 h2 (isGoodRep_of_killed rfl rfl (liftsY h) h3)
end GlobalTheory.PartDims
end
end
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
theorem solution {s : ℕ} (hs : A.fam.Ok s) (h : R.Char F) (hX : GoodStable A.X) (hD : CuspDecomp D) (hM : MultEq R)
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
