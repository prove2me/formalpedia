-- Prove2me | solution 1 for GlobalTheory.T.inertNeighbours_lifts_doubleCoset_translates
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:24:14.48234+00:00
-- url     : https://prove2.me/submissions/73c846ab-7d36-49c7-b9a0-7db66b37cc08

import Mathlib
import Definitions.hex_bb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertNeighboursLiftsDoubleCosetTranslates
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertNeighboursLiftsDoubleCosetTranslatesStatement
import Theorems.hex_a6.hex_ef.Thm_Formalism_DivisionValues_ValuationRepresentative_conjPl_conjPl
import Theorems.hex_18.hex_59.Thm_Formalism_L2_Col_DecoSet_mem_inertNb
import Theorems.hex_dd.hex_86.Thm_Formalism_L2_Col_IsInertNbr_smul_le
import Theorems.hex_10.hex_e9.Thm_Formalism_L2_Col_principal_le_congruence_subgroup
import Theorems.hex_0e.hex_01.Thm_Formalism_L2_Col_unimodGenus_holds
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx
import Theorems.hex_e3.hex_4f.Thm_GlobalTheory_AdIsomCorrection_exists_finE
import Theorems.hex_0b.hex_0a.Thm_GlobalTheory_DefiniteOps_isDC_image
import Theorems.hex_1c.hex_45.Thm_GlobalTheory_DefiniteOps_local_level
import Theorems.hex_26.hex_42.Thm_GlobalTheory_DivDual_Dv_mul
import Theorems.hex_75.hex_f0.Thm_GlobalTheory_DivDual_divAt_inv_and_mul
import Theorems.hex_bd.hex_dd.Thm_GlobalTheory_HeckeDual_idem_of_isPrimeIdem
import Theorems.hex_95.hex_f0.Thm_GlobalTheory_IdemSupport_exists_split
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_24.hex_ef.Thm_GlobalTheory_InertDivUniq_inType_exps_unique
import Theorems.hex_34.hex_f2.Thm_GlobalTheory_InertDoubleCoset_inert_double_cosets
import Theorems.hex_d7.hex_70.Thm_GlobalTheory_InertDoubleCoset_one_mem_KsphC
import Theorems.hex_a9.hex_79.Thm_GlobalTheory_InertExist_exists_suppF_divAt
import Theorems.hex_34.hex_59.Thm_GlobalTheory_InertNbr_IdemOf_mem_idS_zpow_iff
import Theorems.hex_5a.hex_b6.Thm_GlobalTheory_InertNbr_IdemOf_unif_ne
import Theorems.hex_47.hex_1a.Thm_GlobalTheory_InertNbr_conjPl_eq_of_conjP
import Theorems.hex_25.hex_94.Thm_GlobalTheory_InertNbr_coordMod_surj
import Theorems.hex_67.hex_18.Thm_GlobalTheory_InertNbr_decoOf_val
import Theorems.hex_79.hex_5a.Thm_GlobalTheory_InertNbr_decoRaw_mul_idem
import Theorems.hex_32.hex_cd.Thm_GlobalTheory_InertNbr_dualLab_labIn
import Theorems.hex_3e.hex_bd.Thm_GlobalTheory_InertNbr_dv_of_divAt
import Theorems.hex_5b.hex_b6.Thm_GlobalTheory_InertNbr_eq_of_posPart_eq
import Theorems.hex_08.hex_6b.Thm_GlobalTheory_InertNbr_exists_adapted
import Theorems.hex_c0.hex_7e.Thm_GlobalTheory_InertNbr_idemOf_finSw
import Theorems.hex_29.hex_23.Thm_GlobalTheory_InertNbr_inCoord_apply
import Theorems.hex_23.hex_85.Thm_GlobalTheory_InertNbr_inCoord_mem_St
import Theorems.hex_f6.hex_ac.Thm_GlobalTheory_InertNbr_inCoord_supp
import Theorems.hex_05.hex_bb.Thm_GlobalTheory_InertNbr_int_iff_of_St
import Theorems.hex_fb.hex_cc.Thm_GlobalTheory_InertNbr_int_mulVec
import Theorems.hex_55.hex_d8.Thm_GlobalTheory_InertNbr_int_of_away
import Theorems.hex_98.hex_da.Thm_GlobalTheory_InertNbr_inv_mul_int_away
import Theorems.hex_9f.hex_b0.Thm_GlobalTheory_InertNbr_isConjPl_self
import Theorems.hex_d5.hex_1e.Thm_GlobalTheory_InertNbr_labIn_length
import Theorems.hex_25.hex_34.Thm_GlobalTheory_InertNbr_labIn_pairwise
import Theorems.hex_67.hex_ad.Thm_GlobalTheory_InertNbr_mem_St_one
import Theorems.hex_85.hex_f7.Thm_GlobalTheory_InertNbr_mem_ksph
import Theorems.hex_d6.hex_f0.Thm_GlobalTheory_InertNbr_pi_equiv_posPart
import Theorems.hex_0c.hex_8a.Thm_GlobalTheory_InertNbr_posPart_labIn
import Theorems.hex_7c.hex_f2.Thm_GlobalTheory_InertNbr_posPart_pairwise
import Theorems.hex_91.hex_94.Thm_GlobalTheory_InertNbr_posPart_pos
import Theorems.hex_ca.hex_b1.Thm_GlobalTheory_InertNbr_resI_eq_zero
import Theorems.hex_95.hex_e9.Thm_GlobalTheory_LabChar_eq_of_fixed
import Theorems.hex_d0.hex_e5.Thm_GlobalTheory_LabChar_fixed_of_tie
import Theorems.hex_f1.hex_03.Thm_GlobalTheory_LabChar_labels_char
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_ee.hex_a1.Thm_GlobalTheory_SphLabelOps_exists_divAt
import Theorems.hex_10.hex_17.Thm_GlobalTheory_SphLabelOps_exists_real_unif
import Theorems.hex_14.hex_a5.Thm_GlobalTheory_SphLabelOps_isLab_of_divAt
import Theorems.hex_d4.hex_73.Thm_GlobalTheory_SphLabelOps_tie_of_isPrimeIdem
import Theorems.hex_1f.hex_4f.Thm_GlobalTheory_SplitHeckeAdj_eq_conj_of_isConjPl
import Theorems.hex_be.hex_3b.Thm_GlobalTheory_SplitHeckeAdj_fin_inj
import Theorems.hex_5f.hex_e2.Thm_GlobalTheory_SplitHeckeAdj_fin_lift
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Levels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ)
variable [NeZero n] (ST SG : Finset (Pl E))
end Levels
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Lat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Lat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Lat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Lat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Lat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Lat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Lat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section SurjRed
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
end SurjRed
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section SurjRed
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
end SurjRed
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Inj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))
end Inj
end Formalism.L2.Col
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
section Red
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Red
end Formalism.L2.DIV
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Law
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))
end Law
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Law
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))
end Law
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section RedALemmas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end RedALemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section RedALemmas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end RedALemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section RedALemmas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end RedALemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section RedALemmas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end RedALemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section RedALemmas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end RedALemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section RedALemmas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end RedALemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Lat
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Surj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ}
end Surj
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section BaseLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end BaseLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Surj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ}
end Surj
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Inj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))
end Inj
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Inj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] (ST SG : Finset (Pl E))
end Inj
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Inj2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
end Inj2
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.InertNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace IdemOf
variable {Q : Pl E} {ε : E ⊗[F] Formalism.L2.Herm.Af F} (h : IdemOf F Q ε)
include h
end IdemOf
end GlobalTheory.InertNbr
end
end
section
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.InertNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace IdemOf
variable {Q : Pl E} {ε : E ⊗[F] Formalism.L2.Herm.Af F} (h : IdemOf F Q ε)
include h
end IdemOf
end GlobalTheory.InertNbr
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.InertNbr
section Host
open Formalism.L2.Col GlobalTheory.LevSplit GlobalTheory.IdemSupport
variable {D : D7} {V : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {Q : Pl D.host.E} {e : AE D}
variable {c : GL (Fin V.rank) (Lev.EAf D)}
theorem exists_supp_globLat [NeZero V.rank] (hP : IsPrimeIdem Q e e)
    (hU : ∀ x ∈ UAd D.sp.cm V.rank, c * x * c⁻¹ ∈ UA D.sp.cm V.gram) {y : GL (Fin V.rank) (Lev.EAf D)}
    (hy : y ∈ UAd D.sp.cm V.rank) {N' : Submodule (𝓞 D.host.E) (Sp D.host.E V.rank)} (hl : Submodule.IsLattice D.host.E N')
    (hu : Formalism.HermitianLatticesTheory.IsUnimodular (hStd D.host.E V.rank) N') {m : ℕ}
    (l1 : (Q.asIdeal ^ m) • Formalism.UG.CS.globLat y (Formalism.L2.Col.stdLat D.host.E V.rank) ≤ N')
    (l2 : (Q.asIdeal ^ m) • N' ≤ Formalism.UG.CS.globLat y (Formalism.L2.Col.stdLat D.host.E V.rank)) :
    ∃ g : GA D V, SuppF V e g ∧ Formalism.UG.CS.globLat (y * inCoord c g) (Formalism.L2.Col.stdLat D.host.E V.rank) = N' := by
  obtain ⟨y', hy', rfl⟩ := unimodGenus_holds D.sp.cm V.rank N' hl hu
  have hI := idemOf_finSw hP
  have h0 := (supported_group_and_prime_idempotents V).2.2.1 Q e e hP
  obtain ⟨u, -, hu⟩ := GlobalTheory.AdIsomCorrection.exists_finE V _ (hU _ (mul_mem (inv_mem hy) hy'))
  obtain ⟨g₁, g₂, s1, s2, rfl⟩ := exists_split V h0.1 h0.2.1 u
  have e1 : inCoord c g₁ * inCoord c g₂ = y⁻¹ * y' := by
    rw [← map_mul, inCoord_apply, hu]; group
  have e2 : (inCoord c g₂)⁻¹ * (inCoord c g₁)⁻¹ = y'⁻¹ * y := by
    rw [← _root_.mul_inv_rev, e1]; group
  have t1 := inCoord_supp (c := c) s1
  have t1' := inCoord_supp (c := c) ((suppGroup V e).inv_mem s1)
  have t2 := inCoord_supp (c := c) s2
  have t2' := inCoord_supp (c := c) ((suppGroup V (1 - e)).inv_mem s2)
  rw [map_inv] at t1' t2'
  rw [RingHom.map_sub, RingHom.map_one] at t2 t2'
  have hS : inCoord c g₂ ∈ St (1 : GL (Fin V.rank) (Lev.EAf D)) := (mem_St_one _).2
    ⟨int_of_away _ hI.1 hI.mem t1 t2 (Or.inl (by rw [← e1, Units.val_mul])) (GlobalTheory.InertNbr.inv_mul_int_away Q _ hI m y' y l2),
     int_of_away _ hI.1 hI.mem t1' t2' (Or.inr (by rw [← e2, Units.val_mul])) (GlobalTheory.InertNbr.inv_mul_int_away Q _ hI m y y' l1)⟩
  refine ⟨g₁, s1, ?_⟩
  rw [← globLat_mul_St V.rank y' hS]
  congr 1
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, e1, mul_inv_cancel_left]
end Host
end GlobalTheory.InertNbr
end
end
section
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.InertNbr
section Lat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
variable {Q : Pl E} {ε : E ⊗[F] Formalism.L2.Herm.Af F}
theorem quot_equiv (h : IdemOf F Q ε) {ϖ : 𝓞 E} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) (d : Fin n → ℤ)
    (y b : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hb : ε • (b.1 - 1) = b.1 - 1)
    (hD : GlobalTheory.DivDual.Dv (fun z => ∀ i, z i ∈ Formalism.L2.Herm.intAf F E) (· ∈ Formalism.L2.Herm.intAf F E) ε
      (fun i => iA F E ((ϖ : E) ^ d i)) b.1) :
    Nonempty ((Formalism.UG.CS.globLat y (stdLat E n) ⧸ (Formalism.UG.CS.globLat (y * b) (stdLat E n) ⊓
      Formalism.UG.CS.globLat y (stdLat E n)).comap (Formalism.UG.CS.globLat y (stdLat E n)).subtype) ≃ₗ[𝓞 E]
        ∀ i, 𝓞 E ⧸ Q.asIdeal ^ (d i).toNat) := by
  obtain ⟨k, k1, k2, hk⟩ := exists_adapted _ h.1 h.mem (u' := fun i => iA F E (((ϖ : E) ^ d i)⁻¹))
    (fun i => by rw [← map_mul, inv_mul_cancel₀ (zpow_ne_zero _ (IdemOf.unif_ne h2)), map_one]) b hb hD
  have pm : ∀ (g : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) v, pullV (y * g) v = (g⁻¹).1 *ᵥ pullV y v := fun g v => by
    unfold pullV
    rw [_root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
  have hN : Formalism.UG.CS.globLat y (stdLat E n) = Formalism.UG.CS.globLat (y * k) (stdLat E n) := by
    ext v
    rw [mem_globLat, mem_globLat, pm]
    refine ⟨int_mulVec _ k2, fun hv => ?_⟩
    have := int_mulVec _ k1 hv
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  have hJ : ∀ i, Q.asIdeal ^ (d i).toNat ≠ ⊥ := fun i => pow_ne_zero _ Q.ne_bot
  rw [hN]
  refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans ((coordMod (y * k) _ hJ).quotKerEquivOfSurjective (coordMod_surj _ _ hJ))⟩
  ext v
  rw [Submodule.mem_comap, Submodule.mem_inf, Submodule.subtype_apply, and_iff_left v.2, mem_globLat, pm, hk, ← pm,
    LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i => ?_
  exact (((resI_eq_zero _ (hJ i) _).trans (h.mem_idS_zpow_iff h1 h2 (d i)
    ⟨pullV (y * k) v.1 i, (mem_globLat _ v.1).1 v.2 i⟩))).symm
end Lat
end GlobalTheory.InertNbr
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.InertNbr
section Host
open Formalism.L2.Col GlobalTheory.LevSplit GlobalTheory.IdemSupport
variable {D : D7} {V : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {Q : Pl D.host.E} {e : AE D}
variable {c : GL (Fin V.rank) (Lev.EAf D)}
theorem quot_equiv_posPart (hβ : IsBaseFrame V 1 Λ 1) (hP : IsPrimeIdem Q e e) (hc : c ∈ St (1 : GL (Fin V.rank) (Lev.EAf D)))
    {ϖ : 𝓞 D.host.E} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) {d : List ℤ} {g : GA D V} (hg : SuppF V e g)
    (h : DivAt V e (ϖ : D.host.E) d g) (y : GL (Fin V.rank) (Lev.EAf D)) :
    Nonempty ((Formalism.UG.CS.globLat y (Formalism.L2.Col.stdLat D.host.E V.rank) ⧸ (Formalism.UG.CS.globLat (y * inCoord c g) (Formalism.L2.Col.stdLat D.host.E V.rank) ⊓
      Formalism.UG.CS.globLat y (Formalism.L2.Col.stdLat D.host.E V.rank)).comap (Formalism.UG.CS.globLat y (Formalism.L2.Col.stdLat D.host.E V.rank)).subtype)
        ≃ₗ[𝓞 D.host.E] inType Q.asIdeal (posPart d)) := by
  have hD := (dv_of_divAt hβ h).mul (a := (c⁻¹).1) (a' := c.1) (b := c.1) (b' := (c⁻¹).1) c.inv_mul c.mul_inv
    (int_iff_of_St (inv_mem hc)) (int_iff_of_St hc)
  obtain ⟨e1⟩ := quot_equiv (idemOf_finSw hP) h1 h2 (fun i : Fin V.rank => d.getD i.1 0) y (inCoord c g)
    (inCoord_supp hg) (by rw [inCoord_apply]; exact hD)
  obtain ⟨e2⟩ := pi_equiv_posPart Q.asIdeal d h.1
  exact ⟨e1.trans e2⟩
end Host
end GlobalTheory.InertNbr
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.InertNbr
section Host
open Formalism.L2.Col GlobalTheory.LevSplit GlobalTheory.IdemSupport
variable {D : D7} {V : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {Q : Pl D.host.E} {e : AE D}
variable {c : GL (Fin V.rank) (Lev.EAf D)}
theorem isInertNbr_of_divAt (hβ : IsBaseFrame V 1 Λ 1) (hP : IsPrimeIdem Q e e) (hc : c ∈ St (1 : GL (Fin V.rank) (Lev.EAf D)))
    {ϖ : 𝓞 D.host.E} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) {s : List ℕ} (hs : ∀ a ∈ s, 0 < a) {g : GA D V}
    (hg : SuppF V e g) (h : DivAt V e (ϖ : D.host.E) (labIn V.rank s) g) (y : GL (Fin V.rank) (Lev.EAf D)) :
    IsInertNbr Q.asIdeal s (Formalism.UG.CS.globLat y (Formalism.L2.Col.stdLat D.host.E V.rank))
      (Formalism.UG.CS.globLat (y * inCoord c g) (Formalism.L2.Col.stdLat D.host.E V.rank)) := by
  have a1 := quot_equiv_posPart hβ hP hc h1 h2 hg h y
  have h' := (GlobalTheory.DivDual.divAt_inv_and_mul V e _ _ g (GlobalTheory.HeckeDual.idem_of_isPrimeIdem hP).1 (IdemOf.unif_ne h2) h).1
  rw [dualLab_labIn] at h'
  have a2 := quot_equiv_posPart hβ hP hc h1 h2 ((suppGroup V e).inv_mem hg) h' (y * inCoord c g)
  rw [map_inv, mul_inv_cancel_right] at a2
  rw [posPart_labIn _ hs] at a1 a2
  exact ⟨a1, a2⟩
end Host
end GlobalTheory.InertNbr
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.InertNbr
section Sum
open Formalism.L2.Col GlobalTheory.LevSplit GlobalTheory.IdemSupport GlobalTheory.SplitHeckeAdj
variable {D : D7} {V : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {Q : Pl D.host.E} {e : AE D}
  {c : GL (Fin V.rank) (Lev.EAf D)}
theorem sum_reps [NeZero V.rank] (hβ : IsBaseFrame V 1 Λ 1) (hP : IsPrimeIdem Q e e)
    (hc : c ∈ St (1 : GL (Fin V.rank) (Lev.EAf D)))
    (hU : ∀ x, x ∈ UAd D.sp.cm V.rank ↔ c * x * c⁻¹ ∈ UA D.sp.cm V.gram) {SG : Finset (Pl D.host.E)} (hQ : Q ∉ SG)
    {ϖ : 𝓞 D.host.E} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) {s : List ℕ} (hs : InertTypeOk V.rank s)
    {α : GA D V} (hα : SuppF V e α) (hD : DivAt V e (ϖ : D.host.E) (labIn V.rank s) α) {R : Finset (GA D V)}
    (hR : ∀ γ ∈ R, SuppF V e γ) (hrep : IsCosetRep V {k | k ∈ KsphC V ∅ ∧ SuppF V e k} α R)
    {y : GL (Fin V.rank) (Lev.EAf D)} (hy : y ∈ UAd D.sp.cm V.rank) {M : Type} [AddCommMonoid M]
    (ψ : DecoSet D.host.E V.rank ∅ SG → M) :
    ∑ γ ∈ R, ψ (decoOf ∅ SG (y * inCoord c γ)) = ∑ d ∈ (decoOf ∅ SG y).inertNb Q.asIdeal s, ψ d := by
  have hI := idemOf_finSw hP
  have h0 := (supported_group_and_prime_idempotents V).2.2.1 Q e e hP
  have hϖ := IdemOf.unif_ne h2
  have hin : ∀ g : GA D V, inCoord c g ∈ UAd D.sp.cm V.rank := fun g => by
    rw [hU, inCoord_apply]
    have : c * (c⁻¹ * finE V g * c) * c⁻¹ = finE V g := by group
    rw [this]
    exact finE_mem_UA V g
  have hval : ∀ g : GA D V, (decoOf ∅ SG (y * inCoord c g)).1 = decoRaw ∅ SG (y * inCoord c g) := fun g =>
    decoOf_val D.sp.cm ∅ SG (mul_mem hy (hin g))
  have hval0 := decoOf_val D.sp.cm ∅ SG hy
  have hdeco : ∀ g : GA D V, SuppF V e g → (decoRaw ∅ SG (y * inCoord c g)).f = (decoRaw ∅ SG y).f ∧
      (decoRaw ∅ SG (y * inCoord c g)).be = (decoRaw ∅ SG y).be := fun g hg =>
    GlobalTheory.InertNbr.decoRaw_mul_idem ∅ SG Q _ hI (Finset.notMem_empty Q) hQ y _ (inCoord_supp hg)
  have hdiv : ∀ γ ∈ R, DivAt V e (ϖ : D.host.E) (labIn V.rank s) γ := fun γ hγ => by
    obtain ⟨-, k₁, a₁, k₂, a₂, rfl⟩ := hrep.1 γ hγ
    exact (GlobalTheory.DivDual.divAt_inv_and_mul V e _ _ α h0.1 hϖ hD).2 k₁ a₁.1 k₂ a₂.1
  refine Finset.sum_bij (fun γ _ => decoOf ∅ SG (y * inCoord c γ)) (fun γ hγ => ?_) (fun γ hγ γ' hγ' h => ?_)
    (fun d hd => ?_) fun _ _ => rfl
  · rw [DecoSet.mem_inertNb Q.ne_bot]
    refine ⟨?_, ?_, ?_⟩ <;> rw [hval, hval0]
    · exact isInertNbr_of_divAt hβ hP hc h1 h2 hs.2.1 (hR γ hγ) (hdiv γ hγ) y
    · exact (hdeco γ (hR γ hγ)).1
    · exact (hdeco γ (hR γ hγ)).2
  · have h3 : decoRaw ∅ SG (y * inCoord c γ) = decoRaw ∅ SG (y * inCoord c γ') := by
      rw [← hval, ← hval]; exact congrArg Subtype.val h
    have h4 := congruence_subgroup_le_stabilizer _ _ _ (principal_le_congruence_subgroup _ _ _ _
      (mem_principal_of_same_decoration D.sp.cm V.rank ∅ SG (mul_mem hy (hin γ)) (mul_mem hy (hin γ')) h3))
    have e1 : (y * inCoord c γ)⁻¹ * (y * inCoord c γ') = inCoord c (γ⁻¹ * γ') := by
      rw [map_mul, map_inv]; group
    rw [e1, inCoord_mem_St hc] at h4
    have s1 : SuppF V e (γ⁻¹ * γ') := (suppGroup V e).mul_mem ((suppGroup V e).inv_mem (hR γ hγ)) (hR γ' hγ')
    have s0 : SuppF V e 1 := (suppGroup V e).one_mem
    refine (hrep.2 γ' (hrep.1 γ' hγ').2).unique ⟨hγ, (mem_ksph hβ _).2 ⟨h0.2.2.1 _ s1, h4⟩, s1⟩ ⟨hγ', ?_⟩
    rw [inv_mul_cancel]
    exact ⟨GlobalTheory.InertDoubleCoset.one_mem_KsphC V, s0⟩
  · rw [DecoSet.mem_inertNb Q.ne_bot] at hd
    obtain ⟨d1, d2, d3⟩ := hd
    rw [hval0] at d1 d2 d3
    obtain ⟨g, hg, hN⟩ := exists_supp_globLat (c := c) hP (fun x hx => (hU x).1 hx) hy d.2.lat d.2.uni d1.smul_le.1 d1.smul_le.2
    obtain ⟨l, hl, hlD⟩ := GlobalTheory.SphLabelOps.exists_divAt V h0.1 (GlobalTheory.SphLabelOps.tie_of_isPrimeIdem hP) h1 h2 g
    have hself : dualLab l = l := ((GlobalTheory.LabChar.labels_char V Q l).1
      (GlobalTheory.SphLabelOps.isLab_of_divAt hP h1 h2 hl hg hlD)).2.2 (GlobalTheory.LabChar.fixed_of_tie hP)
    obtain ⟨q1⟩ := quot_equiv_posPart hβ hP hc h1 h2 hg hlD y
    rw [hN] at q1
    obtain ⟨q2⟩ := d1.1
    have hps : posPart l = s :=
      GlobalTheory.InertDivUniq.inType_exps_unique Q _ _ (posPart_pairwise hl) (posPart_pos l) hs.1 hs.2.1 ⟨q1.symm.trans q2⟩
    obtain rfl : l = labIn V.rank s := eq_of_posPart_eq hl (labIn_pairwise _ hs.1) (hlD.1.trans hD.1.symm) hself
      (dualLab_labIn _ s) (hps.trans (posPart_labIn _ hs.2.1).symm)
    obtain ⟨a, b, ha, ha', hb, hb', hab⟩ := (GlobalTheory.InertDoubleCoset.inert_double_cosets V Q e hP
      (GlobalTheory.SphLabelOps.exists_real_unif D Q) α hα).2.2 ϖ ϖ _ g h1 h2 h1 h2 hl hg hD hlD
    obtain ⟨γ, ⟨hγ, hK⟩, -⟩ := hrep.2 g ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, hab⟩
    refine ⟨γ, hγ, Subtype.ext ?_⟩
    rw [hval]
    refine Deco.ext ?_ ((hdeco γ (hR γ hγ)).1.trans d2.symm) ((hdeco γ (hR γ hγ)).2.trans d3.symm)
    rw [← hN, ← globLat_mul_St V.rank (y * inCoord c g) ((inCoord_mem_St hc _).2 ((mem_ksph hβ _).1 hK.1).2)]
    show Formalism.UG.CS.globLat _ _ = _
    congr 1
    rw [map_mul, map_inv]; group
end Sum
end GlobalTheory.InertNbr
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.InertNbr
section Sum
open Formalism.L2.Col GlobalTheory.LevSplit GlobalTheory.IdemSupport GlobalTheory.SplitHeckeAdj
variable {D : D7} {V : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {Q : Pl D.host.E} {e : AE D}
  {c : GL (Fin V.rank) (Lev.EAf D)}
theorem exists_hecke (V : HSp D) {n : ℕ} [NeZero n] (h : n = V.rank) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (L : LevDat D.host.E ℂ V.rank) (hβ : IsBaseFrame V 1 Λ 1) (Q : Pl D.host.E) (hQc : conjPrime₂ Q = Q)
    (hoff : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ Q) {SG : Finset (Pl D.host.E)} (hQ : Q ∉ SG)
    (A k : GL (Fin n) (Lev.EAf D)) (hA : A ∈ St (1 : GL (Fin n) (Lev.EAf D)))
    (hAU : ∀ x, x ∈ UAd D.sp.cm n ↔ LiftBrg.castGL h (A * x * A⁻¹) ∈ UA D.sp.cm V.gram)
    (hkU : k ∈ UAd D.sp.cm n) (hk : k ∈ St (1 : GL (Fin n) (Lev.EAf D))) (s : List ℕ) (hs : InertTypeOk V.rank s) :
    ∃ (x : Bridge.Gf V) (R : Finset (Bridge.Gf V)), IsLabElt V Q (labIn V.rank s) x ∧ (∀ a ∈ R, IsLocElt V Q a) ∧
      Bridge.IsDC (levEnv V 1 L).J x R ∧
      ∀ (M : Type) [AddCommMonoid M] (ψ : DecoSet D.host.E n ∅ SG → M) (g : Bridge.Gf V),
        ∑ a ∈ R, ψ (decoOf ∅ SG (A⁻¹ * LiftBrg.castGL h.symm (Formalism.UG.bc (swapAE D) ((g * a : Bridge.Gf V) : GL (Fin V.rank) _)) * A * k)) =
          ∑ d ∈ (decoOf ∅ SG (A⁻¹ * LiftBrg.castGL h.symm (Formalism.UG.bc (swapAE D) (g : GL (Fin V.rank) _)) * A * k)).inertNb
            Q.asIdeal s, ψ d := by
  classical
  subst h
  have hcast : ∀ x : GL (Fin V.rank) (Lev.EAf D), LiftBrg.castGL (rfl : V.rank = V.rank) x = x := fun x => by
    ext i j
    rfl
  simp only [hcast] at hAU ⊢
  have hQc' := conjPl_eq_of_conjP hQc
  obtain ⟨e, f, hP⟩ := (supported_group_and_prime_idempotents V).2.1 Q
  obtain rfl := GlobalTheory.LabChar.eq_of_fixed V hP hQc'
  have hN := ((supported_group_and_prime_idempotents V).2.2.1 Q f f hP).2.2.1
  obtain ⟨x, ϖ, hϖ, h1, h2⟩ := GlobalTheory.SphLabelOps.exists_real_unif D Q
  obtain ⟨α, hα, hD⟩ := GlobalTheory.InertExist.exists_suppF_divAt V Q f x ϖ (labIn V.rank s) hP hϖ h1 h2 (labIn_length hs.2.2)
    (dualLab_labIn _ s)
  obtain ⟨R, hR, hrep⟩ := (GlobalTheory.InertDoubleCoset.inert_double_cosets V Q f hP ⟨x, ϖ, hϖ, h1, h2⟩ α hα).2.1
  have hoff' : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ Q ∧ ¬ Formalism.IndefR.Lev.IsConjPl PP Q := fun PP hPP =>
    ⟨hoff PP hPP, fun hc => hoff PP hPP (by
      have e1 := eq_conj_of_isConjPl hc
      rw [← hQc', e1, Formalism.DivisionValues.ValuationRepresentative.conjPl_conjPl])⟩
  have hlev := GlobalTheory.DefiniteOps.local_level V 1 Λ L hβ Q hoff' hP
  refine ⟨fin V α, R.image (fin V), ⟨f, f, ϖ, α, hP, h1, h2, hN α hα, rfl, hα, hD⟩, fun a ha => ?_,
    GlobalTheory.DefiniteOps.isDC_image (fin V) _ (suppGroup V f) _ hlev.2.2 hlev.1 α hα R hR (fun γ hγ => (hrep.1 γ hγ).2) hrep.2,
    fun M _ ψ g => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨f, f, γ, hP, hN γ (hR γ hγ), rfl, hR γ hγ⟩
  · obtain ⟨g, -, rfl⟩ := fin_lift V g
    have hU : ∀ x, x ∈ UAd D.sp.cm V.rank ↔ (A * k) * x * (A * k)⁻¹ ∈ UA D.sp.cm V.gram := fun x => by
      have e1 : (A * k) * x * (A * k)⁻¹ = A * (k * x * k⁻¹) * A⁻¹ := by group
      rw [e1, ← hAU, Subgroup.mul_mem_cancel_right _ (inv_mem hkU), Subgroup.mul_mem_cancel_left _ hkU]
    have hy : A⁻¹ * finE V g * A * k ∈ UAd D.sp.cm V.rank := by
      refine mul_mem ((hAU _).2 ?_) hkU
      have e1 : A * (A⁻¹ * finE V g * A) * A⁻¹ = finE V g := by group
      rw [e1]
      exact finE_mem_UA V g
    rw [Finset.sum_image fun a ha b hb => fin_inj V (hN a (hR a ha)) (hN b (hR b hb))]
    refine Eq.trans (Finset.sum_congr rfl fun γ _ => ?_)
      (sum_reps hβ hP (mul_mem hA hk) hU hQ h1 h2 hs hα hD hR hrep hy ψ)
    rw [← map_mul]
    show ψ (decoOf ∅ SG (A⁻¹ * finE V (g * γ) * A * k)) = _
    congr 2
    rw [map_mul, inCoord_apply]
    group
end Sum
end GlobalTheory.InertNbr
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.Mem.R3.LiftBrg
end GlobalTheory.Mem.R3.LiftBrg
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
noncomputable section
namespace GlobalTheory.InertNbr
theorem inert_neighbours : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (hX : X.B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc X.B px → X.B.LL)) (tr : TrI X.B px) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (eG : Gc X.B px ≃* G0 L.Pg X.toD7.R.r), I.Ok → ValsIn I → LevOf X I U L → IsPlacewiseIdentity X (px := px) eG → ∀ (cV : ∀ i, CoefA (Vc X.toD7 i)) (i : Fin X.toD7.R.m) (t : TupU I U) (A k : GL (Fin X.B.R.nV) (LiftBrg.EA X)), LiftBrg.FrameOK X I U i t A k →
    ∀ q : ↑((famR X I hX U Xg tr).okI t) × List ℕ, Formalism.L2.Col.InertTypeOk (Vc X.toD7 i).rank q.2 →
    ∃ (x : Bridge.Gf (Vc X.toD7 i)) (R : Finset (Bridge.Gf (Vc X.toD7 i))),
      IsLabElt (Vc X.toD7 i) (q.1.1 : PlI X.B px).1 (labIn (Vc X.toD7 i).rank q.2) x ∧
      (∀ a ∈ R, IsLocElt (Vc X.toD7 i) (q.1.1 : PlI X.B px).1 a) ∧
      Bridge.IsDC (LiftBrg.envL X I hX U Xg tr L cV i t).lev.J x R ∧
      ∀ (M : Type) [AddCommMonoid M] (ψ : Formalism.L2.Col.DecoSet X.toD7.host.E X.B.R.nV ∅ (LiftBrg.sgL X I U t) → M)
        (g : Bridge.Gf (Vc X.toD7 i)),
        ∑ a ∈ R, ψ (LiftBrg.ptL X I U i t A k (g * a)) =
          ∑ e ∈ (LiftBrg.ptL X I U i t A k g).inertNb ((q.1.1 : PlI X.B px).1).asIdeal q.2, ψ e := by
  intro X px I hX U Xg tr L eG _ _ hL _ cV i t A k hF q hs
  obtain ⟨m, hm⟩ := hL.is.βV i
  rw [one_pow] at hm
  have hβ := hL.beta.1 i
  have hQc : Formalism.L2.Col.conjPrime₂ (q.1.1 : PlI X.B px).1 = (q.1.1 : PlI X.B px).1 := (q.1.1 : PlI X.B px).2.1
  have hQ : (q.1.1 : PlI X.B px).1 ∉ LiftBrg.sgL X I U t := fun h => q.1.2 (Or.inr h)
  have hoff : ∀ PP, PP ∈ (L.datVt i t).Pg ∨ PP ∈ (L.datVt i t).Q → PP ≠ (q.1.1 : PlI X.B px).1 := by
    rintro PP (h | h) rfl
    · have h' : (q.1.1 : PlI X.B px).1 ∈ L.Pg := h
      rw [hL.Pg] at h'
      exact (q.1.1 : PlI X.B px).2.2.2 (Or.inr h')
    · refine (hL.is.Q_pl t _ h).2 _ h ?_
      exact isConjPl_self (D := X.toD7) hQc
  rw [hβ] at hm
  have key := exists_hecke (Vc X.toD7 i) (LiftBrg.rkEq X i) (L.ΛV i) (L.datVt i t) hm _ hQc hoff hQ A k hF.2.1 hF.2.2.1
    hF.2.2.2.1 hF.2.2.2.2.1 q.2 hs
  rw [← hβ] at key
  exact key
end GlobalTheory.InertNbr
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
theorem solution : ∀ (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (hX : X.B.fields.Ok) (U : Set I.ι) (Xg : Finset (Gc X.B px → X.B.LL)) (tr : TrI X.B px) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U)) (eG : Gc X.B px ≃* G0 L.Pg X.toD7.R.r), I.Ok → ValsIn I → LevOf X I U L → IsPlacewiseIdentity X (px := px) eG → ∀ (cV : ∀ i, CoefA (Vc X.toD7 i)) (i : Fin X.toD7.R.m) (t : TupU I U) (A k : GL (Fin X.B.R.nV) (LiftBrg.EA X)), LiftBrg.FrameOK X I U i t A k →
    ∀ q : ↑((famR X I hX U Xg tr).okI t) × List ℕ, Formalism.L2.Col.InertTypeOk (Vc X.toD7 i).rank q.2 →
    ∃ (x : Bridge.Gf (Vc X.toD7 i)) (R : Finset (Bridge.Gf (Vc X.toD7 i))),
      IsLabElt (Vc X.toD7 i) (q.1.1 : PlI X.B px).1 (labIn (Vc X.toD7 i).rank q.2) x ∧
      (∀ a ∈ R, IsLocElt (Vc X.toD7 i) (q.1.1 : PlI X.B px).1 a) ∧
      Bridge.IsDC (LiftBrg.envL X I hX U Xg tr L cV i t).lev.J x R ∧
      ∀ (M : Type) [AddCommMonoid M] (ψ : Formalism.L2.Col.DecoSet X.toD7.host.E X.B.R.nV ∅ (LiftBrg.sgL X I U t) → M)
        (g : Bridge.Gf (Vc X.toD7 i)),
        ∑ a ∈ R, ψ (LiftBrg.ptL X I U i t A k (g * a)) =
          ∑ e ∈ (LiftBrg.ptL X I U i t A k g).inertNb ((q.1.1 : PlI X.B px).1).asIdeal q.2, ψ e := by
  first | exact @GlobalTheory.InertNbr.inert_neighbours | exact GlobalTheory.InertNbr.inert_neighbours | (intros; apply GlobalTheory.InertNbr.inert_neighbours <;> assumption)
