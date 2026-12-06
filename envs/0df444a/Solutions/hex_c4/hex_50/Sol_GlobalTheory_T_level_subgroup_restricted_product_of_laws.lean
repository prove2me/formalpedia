-- Prove2me | solution 1 for GlobalTheory.T.level_subgroup_restricted_product_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:00:29.116252+00:00
-- url     : https://prove2.me/submissions/47d67437-cd1a-42bd-a207-ba2a2b0ca10e

import Mathlib
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLaws
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLawsStatement
import Theorems.hex_06.hex_2c.Thm_Formalism_L2_DIV_idemAd_neg
import Theorems.hex_cc.hex_b6.Thm_Formalism_L2_DIV_idemAd_pos
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_dc.hex_b5.Thm_Formalism_L2_DIV_mem_parLev
import Theorems.hex_f0.hex_f3.Thm_GlobalTheory_AdeleBaseChange_exists_toAd
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_IdemSupport_exists_placeIdem
import Theorems.hex_f0.hex_8d.Thm_GlobalTheory_IdemSupport_placeIdem_unique
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_IdemSupport_place_idem
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_37.hex_6b.Thm_GlobalTheory_LevSplit_mem_lev_of_red
import Theorems.hex_56.hex_12.Thm_GlobalTheory_LevelProduct_badPl_finite
import Theorems.hex_64.hex_75.Thm_GlobalTheory_LevelProduct_cmp_mem_GfC
import Theorems.hex_22.hex_79.Thm_GlobalTheory_LevelProduct_cmp_supp
import Theorems.hex_3e.hex_a5.Thm_GlobalTheory_LevelProduct_finE_cmp
import Theorems.hex_15.hex_44.Thm_GlobalTheory_LevelProduct_int_off
import Theorems.hex_4e.hex_d6.Thm_GlobalTheory_LevelProduct_mem_St_of_int
import Theorems.hex_fc.hex_ce.Thm_GlobalTheory_LevelProduct_mem_of_cmp_mem
import Theorems.hex_3a.hex_03.Thm_GlobalTheory_LevelProduct_mt_cmp
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_LevelProduct_one_int
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_LevelProduct_piece_mem_St
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_LevelProduct_redFn_piece
import Theorems.hex_cf.hex_f7.Thm_GlobalTheory_LevelProduct_redFn_piece_eq_one
import Theorems.hex_5c.hex_77.Thm_GlobalTheory_LevelProduct_resS_phi_neg
import Theorems.hex_c3.hex_37.Thm_GlobalTheory_LevelProduct_resS_phi_pos
import Theorems.hex_1e.hex_c7.Thm_GlobalTheory_LevelProduct_triv_gen
import Theorems.hex_92.hex_52.Thm_P2M_GlobalTheory_LevelProduct_piece_conj__2f16edf92584
import Theorems.hex_57.hex_32.Thm_P2M_GlobalTheory_LevelProduct_piece_inv__b6c44d4fca64
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Fin
variable {κ : Type} [CommRing κ] {n : ℕ}
end Fin
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Red
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Red
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {β : GL (Fin n) (E ⊗[F] Af F)} {D : LevDat E LL n}
end Lev
end Formalism.L2.DIV
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
namespace GlobalTheory.LevelProduct
section Adelic
variable {D : D7}
end Adelic
end GlobalTheory.LevelProduct
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
namespace GlobalTheory.LevelProduct
section Adelic
variable {D : D7}
end Adelic
end GlobalTheory.LevelProduct
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
namespace GlobalTheory.LevelProduct
section Level
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
theorem red_cases {x : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} (hS : x ∈ St β) (v : HeightOneSpectrum (𝓞 D.host.F))
    (PP : Pl D.host.E) : redFn β PP (piece (phi_idem' v) x) = redFn β PP x ∨ redFn β PP (piece (phi_idem' v) x) = 1 := by
  by_cases h : PP.under (𝓞 D.host.F) = v
  · exact Or.inl (redFn_piece (phi_idem v) _ hS PP (resS_phi_pos h))
  · exact Or.inr (redFn_piece_eq_one _ (piece_mem_St (phi_idem v) _ hS) PP (resS_phi_neg h))
end Level
end GlobalTheory.LevelProduct
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
namespace GlobalTheory.LevelProduct
section Level
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
theorem cmp_mem_of_mem (hH : L.P.H = ⊥) {g : GA D V} (hg : g ∈ levG V β L) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    cmp V v g ∈ levG V β L := by
  have hx : finE V g ∈ lev D.sp.cm V.gram β L := hg.2
  have hS := parLev_St hx.1
  have hU := finE_mem_UA V (cmp V v g)
  refine ⟨cmp_mem_GfC V v g, ?_⟩
  show finE V (cmp V v g) ∈ lev D.sp.cm V.gram β L
  rw [finE_cmp] at hU ⊢
  have hSv := piece_mem_St (phi_idem v) (phi_idem' v) hS
  have h1 : rTup β L (finE V g) = 1 := by
    have := hx.2
    rw [hH] at this
    exact Subgroup.mem_bot.1 this
  refine mem_lev.2 ⟨mem_parLev.2 ⟨hU, hSv, fun PP hP => ?_, fun PP hP => ?_⟩, ?_⟩
  · rcases red_cases hS v PP with e | e <;> rw [e]
    · exact parLev_g hx.1 hP
    · exact Subgroup.one_mem _
  · rcases red_cases hS v PP with e | e <;> rw [e]
    · exact parLev_q hx.1 hP
    · exact Subgroup.one_mem _
  · rw [hH]
    refine Subgroup.mem_bot.2 (funext fun PP => ?_)
    show upperLeftBlock L.hr (redFn β PP.1 _) = 1
    rcases red_cases hS v PP.1 with e | e <;> rw [e]
    · exact congrFun h1 PP
    · exact blockDiagonalExtendByOnePrimeField_one _ _
end Level
end GlobalTheory.LevelProduct
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IdemSupport
variable {D : D7}
end GlobalTheory.IdemSupport
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IdemSupport
variable {D : D7}
end GlobalTheory.IdemSupport
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
namespace GlobalTheory.LevelProduct
section Adelic
variable {D : D7}
end Adelic
end GlobalTheory.LevelProduct
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
namespace GlobalTheory.LevelProduct
section Adelic
variable {D : D7}
end Adelic
end GlobalTheory.LevelProduct
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
namespace GlobalTheory.LevelProduct
section Adelic
variable {D : D7}
variable (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) (g : GA D V)
theorem cmp_triv : TrivAt V (fE D v) (g * (cmp V v g)⁻¹) := by
  intro a b
  have e1 : mt V g * mt V g⁻¹ = 1 := by rw [← GlobalTheory.IdemSupport.mt_mul, mul_inv_cancel, GlobalTheory.IdemSupport.mt_one]
  have e : mt V (g * (cmp V v g)⁻¹) =
      mt V g * (fE D v • mt V g⁻¹ + (1 - fE D v) • (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D))) := by
    rw [← map_inv, GlobalTheory.IdemSupport.mt_mul, mt_cmp]
  rw [e]
  exact triv_gen (fE_idem v) _ _ e1 a b
end Adelic
end GlobalTheory.LevelProduct
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
namespace GlobalTheory.LevelProduct
section Level
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
theorem finite_cmp (g : GA D V) : {v | cmp V v g ∉ levG V β L}.Finite := by
  obtain ⟨ι, hι⟩ := GlobalTheory.AdeleBaseChange.exists_toAd D.host.F D.host.E
  have hB : ((⋃ i, ⋃ j, badPl ι ((β⁻¹ * finE V g * β).1 i j)) ∪ (⋃ i, ⋃ j, badPl ι ((β⁻¹ * (finE V g)⁻¹ * β).1 i j)) ∪
      ((fun Q : HeightOneSpectrum (𝓞 D.host.E) => Q.under (𝓞 D.host.F)) '' ((L.Pg : Set _) ∪ (L.Q : Set _)))).Finite :=
    ((Set.finite_iUnion fun i => Set.finite_iUnion fun j => badPl_finite _).union
      (Set.finite_iUnion fun i => Set.finite_iUnion fun j => badPl_finite _)).union
      ((L.Pg.finite_toSet.union L.Q.finite_toSet).image _)
  refine hB.subset fun v hv => ?_
  by_contra hvB
  apply hv
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hvB
  obtain ⟨⟨a1, a2⟩, a3⟩ := hvB
  have hS : piece (phi_idem' v) (finE V g) ∈ St β := by
    refine mem_St_of_int (fun i j => ?_) (fun i j => ?_)
    · rw [piece_conj']
      exact int_off hι (a1 i j) (one_int i j)
    · rw [piece_inv', piece_conj']
      exact int_off hι (a2 i j) (one_int i j)
  have hU := finE_mem_UA V (cmp V v g)
  refine ⟨cmp_mem_GfC V v g, ?_⟩
  show finE V (cmp V v g) ∈ lev D.sp.cm V.gram β L
  rw [finE_cmp] at hU ⊢
  refine mem_lev_of_red _ _ β L _ hU hS fun PP hPP => ?_
  refine redFn_piece_eq_one _ hS PP (resS_phi_neg fun e => a3 ⟨PP, ?_, e⟩)
  exact hPP.imp (fun h => h) (fun h => h)
end Level
end GlobalTheory.LevelProduct
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IdemSupport GlobalTheory.LevSplit
namespace GlobalTheory.LevelProduct
theorem levProd_of_laws : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type)
    [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → ∀ i, LevProd R i := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F _ _ i
  have hH : (R.datWp i R.triv).P.H = ⊥ := rfl
  refine ⟨fun k hk => hk.1, fun k _ => ?_, fun v => cmp (Wc D i) v, fun v f hf g => ?_, fun g hg =>
    ⟨⟨fun h v => cmp_mem_of_mem hH h v, mem_of_cmp_mem hH hg⟩, finite_cmp g⟩⟩
  · unfold levChi levFn
    have h1 : ∀ x, ext1 (R.datWp i R.triv).P.H (R.datWp i R.triv).P.chi x = 1 := by
      intro x
      unfold ext1
      split_ifs <;> rfl
    rw [h1, one_mul, Finset.prod_eq_one, Finset.prod_eq_one, one_mul, Units.val_one]
    · intro PP hP
      exact absurd hP (Finset.notMem_empty _)
    · intro PP _
      exact Finset.prod_eq_one fun c hc => absurd hc (Finset.notMem_empty _)
  · obtain ⟨ε, hε, rfl⟩ := hf
    obtain rfl := placeIdem_unique hε (epsF_spec v)
    exact ⟨cmp_supp _ v g, cmp_triv _ v g⟩
end GlobalTheory.LevelProduct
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → ∀ i, LevProd R i := by
  first | exact @GlobalTheory.LevelProduct.levProd_of_laws | exact GlobalTheory.LevelProduct.levProd_of_laws | (intros; apply GlobalTheory.LevelProduct.levProd_of_laws <;> assumption)
