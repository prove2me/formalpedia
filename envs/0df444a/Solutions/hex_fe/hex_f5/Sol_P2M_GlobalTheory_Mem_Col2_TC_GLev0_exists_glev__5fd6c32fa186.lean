-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_Col2_TC_GLev0_exists_glev__5fd6c32fa186
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:24:46.668157+00:00
-- url     : https://prove2.me/submissions/57e8d871-0788-4c5a-bf3a-bcfba40dec16

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_7a.hex_16.Thm_Formalism_L2_DIV_hat_selfdual
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_4a.hex_22.Thm_Formalism_L2_DIV_standard_definite_unimodular
import Theorems.hex_85.hex_e9.Thm_Formalism_L2_DIV_stdSpace_gram
import Theorems.hex_a2.hex_28.Thm_Formalism_UG_P_afsplitU_mem
import Theorems.hex_8d.hex_a0.Thm_Formalism_UG_P_afsplit_prV_inclE
import Theorems.hex_d8.hex_c4.Thm_Formalism_UG_P_csDual_span
import Theorems.hex_3e.hex_ac.Thm_Formalism_UG_P_csGlob_int
import Theorems.hex_eb.hex_36.Thm_Formalism_UG_P_csScale_glob
import Theorems.hex_2f.hex_ea.Thm_Formalism_UG_P_csSpan_back
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds
import Theorems.hex_d7.hex_5d.Thm_Formalism_UG_P_global_lattice_one_holds
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_CharValCompare_val_of_notMem
import Theorems.hex_2f.hex_ca.Thm_GlobalTheory_Mem_Col2_IsPtOf_of_extTo
import Theorems.hex_67.hex_cc.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_congr
import Theorems.hex_c0.hex_80.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_mul
import Theorems.hex_38.hex_6a.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_unique
import Theorems.hex_f3.hex_97.Thm_GlobalTheory_Mem_Col2_LevRead_bc_adAt_congr
import Theorems.hex_10.hex_06.Thm_GlobalTheory_Mem_Col2_LevRead_eq_of_smul_eq
import Theorems.hex_26.hex_34.Thm_GlobalTheory_Mem_Col2_LevRead_eq_red
import Theorems.hex_f7.hex_06.Thm_GlobalTheory_Mem_Col2_LevRead_exists_hasRes
import Theorems.hex_67.hex_2a.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_pullV
import Theorems.hex_cf.hex_9c.Thm_GlobalTheory_Mem_Col2_LevRead_isRed_one
import Theorems.hex_33.hex_7e.Thm_GlobalTheory_Mem_Col2_LevRead_one_tmul_mem
import Theorems.hex_6c.hex_a3.Thm_GlobalTheory_Mem_Col2_LevRead_phi_prV_lt
import Theorems.hex_4d.hex_c5.Thm_GlobalTheory_Mem_Col2_LevRead_pullV_mul
import Theorems.hex_ce.hex_a0.Thm_GlobalTheory_Mem_Col2_LevRead_resPhi_algebraMap
import Theorems.hex_ba.hex_f5.Thm_GlobalTheory_Mem_Col2_LevRead_resPhi_eq_zero_iff
import Theorems.hex_30.hex_30.Thm_GlobalTheory_Mem_Col2_LevRead_residue_eq_zero_iff
import Theorems.hex_6b.hex_65.Thm_GlobalTheory_Mem_Col2_LevRead_smul_N
import Theorems.hex_61.hex_79.Thm_GlobalTheory_Mem_Col2_LevRead_tmul_one_mem
import Theorems.hex_7c.hex_df.Thm_GlobalTheory_Mem_Col2_LevRead_valued_natCast
import Theorems.hex_cd.hex_12.Thm_GlobalTheory_Mem_Col2_PtExist_carries_globLat
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_Mem_Col2_PtExist_hasRes_redA
import Theorems.hex_39.hex_62.Thm_GlobalTheory_Mem_Col2_PtExist_mulVec_int
import Theorems.hex_14.hex_db.Thm_GlobalTheory_Mem_Col2_TC_GLev0_T_notMem
import Theorems.hex_f2.hex_67.Thm_GlobalTheory_Mem_Col2_TC_GLev0_bc_conj
import Theorems.hex_61.hex_5c.Thm_GlobalTheory_Mem_Col2_TC_GLev0_chr_colLev
import Theorems.hex_26.hex_61.Thm_GlobalTheory_Mem_Col2_TC_GLev0_conj_eq
import Theorems.hex_3c.hex_f1.Thm_GlobalTheory_Mem_Col2_TC_GLev0_coset0
import Theorems.hex_57.hex_72.Thm_GlobalTheory_Mem_Col2_TC_GLev0_exists_natCast
import Theorems.hex_02.hex_5d.Thm_GlobalTheory_Mem_Col2_TC_GLev0_frame_one
import Theorems.hex_e1.hex_67.Thm_GlobalTheory_Mem_Col2_TC_GLev0_g_mem_under
import Theorems.hex_20.hex_66.Thm_GlobalTheory_Mem_Col2_TC_GLev0_inJ_iff
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_Mem_Col2_TC_GLev0_k_triv
import Theorems.hex_ee.hex_d6.Thm_GlobalTheory_Mem_Col2_TC_GLev0_lamJ_zero
import Theorems.hex_cf.hex_54.Thm_GlobalTheory_Mem_Col2_TC_GLev0_levelTwistPrimes_stepZero_character_eq_one
import Theorems.hex_31.hex_e2.Thm_GlobalTheory_Mem_Col2_TC_GLev0_levelTypePrimes_stepZero_eq_colLev
import Theorems.hex_95.hex_bc.Thm_GlobalTheory_Mem_Col2_TC_GLev0_loc_comm
import Theorems.hex_14.hex_4c.Thm_GlobalTheory_Mem_Col2_TC_GLev0_loc_int
import Theorems.hex_47.hex_81.Thm_GlobalTheory_Mem_Col2_TC_GLev0_loc_inv_ne
import Theorems.hex_26.hex_43.Thm_GlobalTheory_Mem_Col2_TC_GLev0_loc_mem_U
import Theorems.hex_4b.hex_a6.Thm_GlobalTheory_Mem_Col2_TC_GLev0_mem_colLev_zero
import Theorems.hex_68.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_GLev0_norm_additiveCharacter_typePrime_eq_one
import Theorems.hex_d4.hex_16.Thm_GlobalTheory_Mem_Col2_TC_GLev0_notMem_twistPrimes_initialTuple
import Theorems.hex_30.hex_3d.Thm_GlobalTheory_Mem_Col2_TC_GLev0_phi_one_tmul
import Theorems.hex_e0.hex_55.Thm_GlobalTheory_Mem_Col2_TC_GLev0_prod_places
import Theorems.hex_c4.hex_34.Thm_GlobalTheory_Mem_Col2_TC_GLev0_redM_mat
import Theorems.hex_53.hex_72.Thm_GlobalTheory_Mem_Col2_TC_GLev0_sig_eq
import Theorems.hex_b7.hex_6e.Thm_GlobalTheory_Mem_Col2_TC_GLev0_supSum_inv
import Theorems.hex_90.hex_f9.Thm_GlobalTheory_Mem_Col2_TC_GLev0_ufGL_eq_one
import Theorems.hex_26.hex_51.Thm_GlobalTheory_Mem_Col2_TC_GLev0_under_ne_of_vT
import Theorems.hex_fb.hex_b5.Thm_GlobalTheory_Mem_Col2_TC_GLev0_vGs_inj
import Theorems.hex_cc.hex_e9.Thm_GlobalTheory_Mem_Col2_TC_GLev0_valued_conj_le
import Theorems.hex_bf.hex_f3.Thm_GlobalTheory_Mem_Col2_adAt_inclE
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Ok
open Formalism.UG
end Ok
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Ok
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ)
end Ok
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
section Ok
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ)
end Ok
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Ok
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ)
end Ok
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
section Ok2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ}
end Ok2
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
section Ok2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ}
end Ok2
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
section Ok2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
end Ok2
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Ok2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
end Ok2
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
section RedALemmas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end RedALemmas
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
section Ok2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {n : ℕ}
variable (hc : Formalism.BasicNotions.CMData F E) [NeZero n] (ST SG : Finset (Pl E))
end Ok2
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Ker
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Ker
end Formalism.L2.Col
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Res
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {E}
variable {F}
end Res
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Res
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {E}
variable {F}
end Res
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Res
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {E}
variable {F}
end Res
end Formalism.L2.DIV
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Ker
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Ker
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Ker
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Ker
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Ker
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
open scoped Pointwise
end Ker
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Ker
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Ker
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
section Final
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
end Final
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.LevRead
section Pts
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {hc : CMData F E} {n : ℕ}
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
theorem exists_pt [NeZero n] (hQ : ∀ P, P ∉ Q) {g : GL (Fin n) (AfE F E)} (hg : g ∈ Formalism.L2.Herm.UstdAf hc n) :
    ∃ q : DecoF E n ST SG Q, IsPtOf hc g q := by
  classical
  refine ⟨⟨(⟨_, decorated_lattice_exists hc n ST SG g hg⟩, fun P => absurd P.2 (hQ _)), fun P => absurd P.2 (hQ _)⟩, hg,
    PtExist.carries_globLat g, fun P v hv i hi => ?_, fun P v hv i => ?_, fun P => absurd P.2 (hQ _)⟩
  · have e : lastIdx n = i := Fin.ext (by simp [lastIdx]; omega)
    replace hv : v ∈ Formalism.UG.CS.globLat g (Formalism.L2.Col.stdLat E n) := hv
    show HasRes _ _ ((decoRaw ST SG g).f P v)
    simp only [decoRaw]
    rw [if_pos (le_locP _ _ hv), e]
    exact PtExist.hasRes_redA _ ((mem_globLat g v).1 hv i)
  · replace hv : v ∈ Formalism.UG.CS.globLat g (Formalism.L2.Col.stdLat E n) := hv
    show HasRes _ _ ((decoRaw ST SG g).be P v i)
    simp only [decoRaw]
    rw [if_pos (le_locP _ _ hv)]
    exact PtExist.hasRes_redA _ ((mem_globLat g v).1 hv i)
end Pts
end GlobalTheory.Mem.Col2.LevRead
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
theorem chi_eq (hI : I.Ok) {u : B.Word} {Lb : Unit → Submodule (𝓞 B.host.E) (Fin (B.R.N 0) → B.host.E)}
    {U : Unit → Subgroup (GA B (B.R.N 0))} {chi : ∀ β, U β →* ℂˣ} {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
    {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
    (hR : I.Reads u I.mu0 0 (fun _ => ()) Lb U chi y st k) (c : (I.stp u I.mu0 0).Cl) {x m : GA B (B.R.N 0)}
    (hx : x ∈ U ()) (hxm : y c * x * k () = y c * k () * m⁻¹) (hu : y c * x * k () ∈ Formalism.L2.Herm.UstdAf B.sp.cm (B.R.N 0))
    {A : ∀ w : (B.primes X).vGs, Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (𝓞 B.host.E ⧸ w.1.asIdeal)}
    (hA : ∀ w : (B.primes X).vGs, IsRed w.1 m (A w)) :
    ∃ h : GLG B.host.E (B.R.N 0) (B.primes X).vGs, (∀ w, h w ∈ (colLev I.Ch 0 w).H) ∧ (∀ w, (h w : Matrix _ _ _) = A w) ∧
      ((chi () ⟨x, hx⟩ : ℂˣ) : ℂ) = B.embLL (∏ w : (B.primes X).vGs,
        I.Ch.psi0 w (supSum B.R.k (SX B.R.k B.R.m 0) ((h w : GL _ _) : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) _))) := by
  have hQ := notMem_twistPrimes_initialTuple I
  haveI : NeZero (B.R.N 0) := ⟨by have := B.R.m_add_three_le_k; simp [Ranks.N]; omega⟩
  set p0 := ((I.stp u I.mu0 0).rep c).1.1 with hp0def
  have hp0 : IsPtOf B.sp.cm (y c * k ()) p0 :=
    (hR.pt c).of_extTo (fun P hP => absurd hP (hQ P)) (Finset.disjoint_right.2 fun {P} hP => absurd hP (hQ P))
  obtain ⟨q, hq⟩ := exists_pt (ST := (B.primes X).vT u) (SG := (B.primes X).vGs) hQ hu
  obtain ⟨κ, hg, he, -⟩ := (hR.lev c x q hq).1 hx
  have hγ : κ.1 = 1 := ufGL_eq_one hg
  have hq' : IsPtOf B.sp.cm (y c * x * k ()) (((I.stp u I.mu0 0).act c.1 κ ((I.stp u I.mu0 0).rep c)).1.1) := by
    rw [he]; exact hq
  have hchr := hR.chr c ⟨x, hx⟩ κ hg hq'
  have e : ((I.stp u I.mu0 0).act c.1 κ ((I.stp u I.mu0 0).rep c)).1.1 =
      ((1, κ.2.1.1, κ.2.2.1) : UF B.host.E (B.R.N 0) × GLG B.host.E (B.R.N 0) (B.primes X).vGs ×
        GLQ B.host.E (B.R.N 0) (QE I.sel (I.tup I.mu0 : Chr B.fields.F B.fields.E B.fields.K))) • p0 := by
    rw [← hγ]
    rfl
  rw [e, hxm] at hq'
  have hmem : (κ.2.1 : GLG B.host.E (B.R.N 0) (B.primes X).vGs) ∈ (colLev I.Ch 0).grp := by
    have h3 := κ.2.1.2
    generalize (κ.2.1 : GLG B.host.E (B.R.N 0) (B.primes X).vGs) = g at h3
    rwa [levelTypePrimes_stepZero_eq_colLev I hI u c.1] at h3
  refine ⟨κ.2.1, fun w => hmem w (Set.mem_univ _), fun w => (eq_red hp0 hq' w (hA w)).symm, ?_⟩
  rw [hchr]
  congr 1
  show (((levGAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) 0 c.1).chr κ.2.1 *
    (levQAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) 0 c.1).chr κ.2.2 : B.LLˣ) : B.LL) = _
  rw [levelTwistPrimes_stepZero_character_eq_one I hI u c.1, mul_one, chr_colLev I _ (levelTypePrimes_stepZero_eq_colLev I hI u c.1)]
end GlobalTheory.Mem.Col2.TC.GLev0
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.LevRead
section Res
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable {F : Type} [Field F] [NumberField F] [Algebra F E] {n : ℕ}
theorem exists_isRed {x : GL (Fin n) (AfE F E)}
    (h : ∀ i j, Valued.v (adAt F P ((x : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1)
    (h' : ∀ i j, Valued.v (adAt F P (((x⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1) :
    ∃ A : GL (Fin n) (𝓞 E ⧸ P.asIdeal), IsRed P x A := by
  choose A hA using fun i j => exists_hasRes (h i j)
  choose B hB using fun i j => exists_hasRes (h' i j)
  have h1 : IsRed P x (Matrix.of A) := hA
  have h2 : IsRed P x⁻¹ (Matrix.of B) := hB
  have h3 := h1.mul h2
  rw [mul_inv_cancel] at h3
  have h4 := h3.unique isRed_one
  exact ⟨⟨_, _, h4, mul_eq_one_comm.1 h4⟩, h1⟩
end Res
end GlobalTheory.Mem.Col2.LevRead
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
section Generic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
theorem exists_red_conj (S : StepLevel F E σ J T f bad) {w : HeightOneSpectrum (𝓞 E)} (hw : w.under (𝓞 F) = v)
    (hL : ∀ y, y ∈ latS (F := F) (v.adicCompletion F) (intV E v) S.Lb ↔ ∀ b, y b ∈ intV E v)
    {k x : GL (Fin n) (AfE F E)} (hk : bc (prV (E := E) v) k = 1) (hx : x ∈ S.U) :
    ∃ A : GL (Fin n) (𝓞 E ⧸ w.asIdeal), IsRed w (k⁻¹ * x⁻¹ * k) A.1 ∧ IsRed w x (A⁻¹).1 := by
  have einv : (k⁻¹ * x⁻¹ * k)⁻¹ = k⁻¹ * x * k := by group
  obtain ⟨A, hA⟩ := exists_isRed (P := w) (x := k⁻¹ * x⁻¹ * k) (valued_conj_le S hw hL hk (inv_mem hx))
    (by rw [einv]; exact valued_conj_le S hw hL hk hx)
  obtain ⟨A', hA'⟩ := exists_isRed (P := w) (x := k⁻¹ * x * k) (valued_conj_le S hw hL hk hx)
    (by rw [← einv, inv_inv]; exact valued_conj_le S hw hL hk (inv_mem hx))
  have h4 := hA'.mul hA
  rw [← einv, inv_mul_cancel] at h4
  have e1 : A' = A⁻¹ := eq_inv_of_mul_eq_one_left (Units.ext (h4.unique isRed_one))
  exact ⟨A, hA, e1 ▸ hA'.congr hw (bc_conj hk x)⟩
end Generic
end GlobalTheory.Mem.Col2.TC.GLev0
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.LevRead
section Places
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
theorem mem_latS_iff {v : HeightOneSpectrum (𝓞 F)} {L : Submodule (𝓞 E) (Fin n → E)} {T : ℕ} (hT : (T : 𝓞 F) ∉ v.asIdeal)
    (h1 : ∀ x ∈ L, ∀ j, ∃ r : 𝓞 E, x j = r) (h2 : ∀ j, (Pi.single j (T : E) : Fin n → E) ∈ L)
    (y : Fin n → E ⊗[F] v.adicCompletion F) :
    y ∈ latS (F := F) (v.adicCompletion F) (intV E v) L ↔ ∀ b, y b ∈ intV E v := by
  classical
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      intro b
      obtain ⟨r, hr⟩ := h1 z hz b
      show inclE (F := F) (v.adicCompletion F) (z b) ∈ _
      rw [hr]
      exact tmul_one_mem v r
    | zero => exact fun _ => zero_mem _
    | add x y _ _ hx hy => exact fun b => add_mem (hx b) (hy b)
    | smul a x _ hx => exact fun b => mul_mem a.2 (hx b)
  · intro hy
    have hv : Valued.v (T : v.adicCompletion F) = 1 := by
      rw [valued_natCast]
      exact CharValCompare.val_of_notMem hT
    have h0 : (T : v.adicCompletion F) ≠ 0 := fun h => by rw [h, map_zero] at hv; exact zero_ne_one hv
    have hi : (T : v.adicCompletion F)⁻¹ ∈ v.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hv, inv_one]
    have e1 : (1 : E) ⊗ₜ[F] (T : v.adicCompletion F)⁻¹ * inclE (F := F) (v.adicCompletion F) (T : E) = 1 := by
      rw [map_natCast, ← map_natCast (Algebra.TensorProduct.includeRight (R := F) (A := E) (B := v.adicCompletion F))]
      show (1 : E) ⊗ₜ[F] _ * (1 : E) ⊗ₜ[F] _ = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ h0]
      rfl
    have e : y = ∑ j, (⟨_, mul_mem (hy j) (one_tmul_mem (E := E) v hi)⟩ : intV E v) •
        fun i => inclE (F := F) (v.adicCompletion F) ((Pi.single j (T : E) : Fin n → E) i) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · show _ = y i * _ * inclE (F := F) (v.adicCompletion F) ((Pi.single i (T : E) : Fin n → E) i)
        rw [Pi.single_eq_same, mul_assoc, e1, mul_one]
      · intro j _ hj
        show y j * _ * inclE (F := F) (v.adicCompletion F) ((Pi.single j (T : E) : Fin n → E) i) = 0
        rw [Pi.single_eq_of_ne hj.symm, map_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h2 j, rfl⟩)
end Places
end GlobalTheory.Mem.Col2.LevRead
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
theorem latS_iff {u : B.Word} {L : Submodule (𝓞 B.host.E) (Fin (B.R.N 0) → B.host.E)}
    (hL : ∀ x, x ∈ L ↔ x ∈ baseL B (B.R.N 0) (X.piT u)) {i : Fin 2} {v : HeightOneSpectrum (𝓞 B.host.F)}
    (h : (B.host.g i : 𝓞 B.host.F) ∈ v.asIdeal) (y : Fin (B.R.N 0) → B.host.E ⊗[B.host.F] v.adicCompletion B.host.F) :
    y ∈ latS (F := B.host.F) (v.adicCompletion B.host.F) (intV B.host.E v) L ↔ ∀ b, y b ∈ intV B.host.E v := by
  classical
  refine mem_latS_iff (T_notMem X u i h) (fun x hx j => ?_) (fun j => (hL _).2 fun b => ?_) y
  · obtain ⟨r, hr, -⟩ := (hL x).1 hx j
    exact ⟨r, hr⟩
  · have hPr := (BasePrimes.primes_ok B X).1
    refine ⟨if b = j then (B.T u : 𝓞 B.host.E) else 0, ?_, fun _ => ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · split_ifs
      · refine ⟨B.fields.conjO ((B.primes X).piT u), ?_⟩
        rw [hPr.piT_norm u]
      · exact dvd_zero _
end GlobalTheory.Mem.Col2.TC.GLev0
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
end GlobalTheory.Mem.Col2.TC.GLev0
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
section Level
variable {u : B.Word} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 B.host.F))}
  (S : StepLevel B.host.F B.host.E B.sp.cm.sig (1 : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) B.host.E) T f bad)
  {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
  {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
  (hR : I.Reads u I.mu0 0 (fun _ => ()) (fun _ => S.Lb) (fun _ => S.U) (fun _ => S.chi) y st k)
  (G : GLoc B.host.F B.host.E B.sp.cm.sig B.host.g)
include hR
theorem chi_prod (hI : I.Ok) (x : S.U) : ∃ h : GLG B.host.E (B.R.N 0) (B.primes X).vGs,
    (∀ w, h w ∈ uniUT (B.R.N 0) (𝓞 B.host.E ⧸ w.1.asIdeal) B.R.k []) ∧ (∀ w : (B.primes X).vGs, IsRed w.1 x.1 ((h w)⁻¹).1) ∧
      ((S.chi x : ℂˣ) : ℂ) = ∏ w : (B.primes X).vGs, B.embLL (I.Ch.psi0 w (supSum B.R.k (SX B.R.k B.R.m 0) (h w).1)) := by
  obtain ⟨c, -⟩ := hR.onto ()
  obtain ⟨p, hp, -⟩ := hR.k_std ()
  have hex : ∀ w : (B.primes X).vGs, ∃ A : GL (Fin (B.R.N 0)) (𝓞 B.host.E ⧸ w.1.asIdeal),
      IsRed w.1 ((k ())⁻¹ * x.1⁻¹ * k ()) A.1 ∧ IsRed w.1 x.1 (A⁻¹).1 := fun w => by
    obtain ⟨i, hi⟩ := mem_vGs.1 w.2
    exact exists_red_conj S rfl (latS_iff (hR.lb ()) (g_mem_under hi)) (k_triv I S hR (g_mem_under hi)) x.2
  choose A hA hA' using hex
  have hy : y c ∈ Formalism.L2.Herm.UstdAf B.sp.cm (B.R.N 0) :=
    (mul_inv_cancel_right (y c) (k ())) ▸ mul_mem (hR.pt c).uni (inv_mem hp.uni)
  obtain ⟨h, h1, h2, h3⟩ := chi_eq I hI hR c x.2 (conj_eq (y c) x.1 (k ()))
    (mul_mem (mul_mem hy ((S.U_eq _).1 x.2).1) hp.uni) hA
  refine ⟨h, fun w => (mem_colLev_zero I).1 (h1 w), fun w => ?_, h3.trans (map_prod _ _ _)⟩
  have e : h w = A w := Units.ext (h2 w)
  exact e ▸ hA' w
end Level
end GlobalTheory.Mem.Col2.TC.GLev0
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.LevRead
section Places
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
section Phi
variable {v : HeightOneSpectrum (𝓞 F)} (φ : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
  (hφ : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = a)
end Phi
end Places
end GlobalTheory.Mem.Col2.LevRead
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.LevRead
section Places
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
section Phi
variable {v : HeightOneSpectrum (𝓞 F)} (φ : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
  (hφ : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = a)
section Prime
variable {w : HeightOneSpectrum (𝓞 E)}
  (hw : ∀ r : 𝓞 E, r ∈ w.asIdeal ↔ Valued.v (φ (inclE (F := F) (v.adicCompletion F) (r : E))) < 1)
include hφ hw
theorem residue_phi {z : AfE F E} {r : 𝓞 E}
    (hr : Valued.v (adAt F w z - algebraMap E (w.adicCompletion E) (algebraMap (𝓞 E) E r)) < 1) :
    ∃ h : φ (prV (E := E) v z) ∈ v.adicCompletionIntegers F,
      IsLocalRing.residue (v.adicCompletionIntegers F) ⟨_, h⟩ = resPhi φ r := by
  rw [← adAt_inclE F, ← map_sub] at hr
  have h1 := phi_prV_lt φ hφ hw hr
  rw [map_sub (prV (E := E) v), map_sub φ, afsplit_prV_inclE] at h1
  have h2 : φ (prV (E := E) v z) ∈ v.adicCompletionIntegers F := by
    have h3 : φ (prV (E := E) v z) - φ (inclE (F := F) (v.adicCompletion F) (algebraMap (𝓞 E) E r)) ∈
      v.adicCompletionIntegers F := h1.le
    have := add_mem h3 (phi_int φ r)
    rwa [sub_add_cancel] at this
  refine ⟨h2, ?_⟩
  have e : resPhi φ r = IsLocalRing.residue (v.adicCompletionIntegers F) ⟨_, phi_int φ r⟩ := rfl
  rw [e, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact h1
end Prime
end Phi
end Places
end GlobalTheory.Mem.Col2.LevRead
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.LevRead
section Places
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
section Phi
variable {v : HeightOneSpectrum (𝓞 F)} (φ : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F)
  (hφ : ∀ a : v.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = a)
include hφ
theorem exists_prime : ∃ (w : HeightOneSpectrum (𝓞 E)) (ρ : 𝓞 E ⧸ w.asIdeal →+* Formalism.L2.Forms.kv F v), w.under (𝓞 F) = v ∧
    (∀ r : 𝓞 E, r ∈ w.asIdeal ↔ Valued.v (φ (inclE (F := F) (v.adicCompletion F) (r : E))) < 1) ∧
    ∀ (z : AfE F E) (c : 𝓞 E ⧸ w.asIdeal), HasRes w (adAt F w z) c →
      ∃ h : φ (prV (E := E) v z) ∈ v.adicCompletionIntegers F, IsLocalRing.residue (v.adicCompletionIntegers F) ⟨_, h⟩ = ρ c := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  obtain ⟨w, hw0⟩ : ∃ w : HeightOneSpectrum (𝓞 E), ∀ r, r ∈ w.asIdeal ↔ resPhi φ r = 0 :=
    ⟨⟨RingHom.ker (resPhi φ), RingHom.ker_isPrime _, fun h => by
      have h1 : algebraMap (𝓞 F) (𝓞 E) a ∈ RingHom.ker (resPhi φ) := (resPhi_algebraMap φ hφ a).2 ha
      rw [h, Ideal.mem_bot] at h1
      exact ha0 (by simpa using h1)⟩, fun _ => Iff.rfl⟩
  have hw := fun r => (hw0 r).trans (resPhi_eq_zero_iff φ r)
  have hu : w.under (𝓞 F) = v := HeightOneSpectrum.ext (Ideal.ext fun a => (hw0 _).trans (resPhi_algebraMap φ hφ a))
  refine ⟨w, Ideal.Quotient.lift _ (resPhi φ) fun r hr => (hw0 r).1 hr, hu, hw, ?_⟩
  rintro z _ ⟨r, rfl, hr⟩
  rw [Ideal.Quotient.lift_mk]
  exact residue_phi φ hφ hw hr
end Phi
end Places
end GlobalTheory.Mem.Col2.LevRead
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
theorem exists_w (G : GLoc B.host.F B.host.E B.sp.cm.sig B.host.g) (hG : G.piG = X.piG) (i : Fin 2)
    (v : HeightOneSpectrum (𝓞 B.host.F)) (h : (B.host.g i : 𝓞 B.host.F) ∈ v.asIdeal) :
    ∃ w ∈ (B.primes X).vG i, ∃ ρ : 𝓞 B.host.E ⧸ w.asIdeal →+* Formalism.L2.Forms.kv B.host.F v, w.under (𝓞 B.host.F) = v ∧
      ∀ (z : AfE B.host.F B.host.E) (c : 𝓞 B.host.E ⧸ w.asIdeal), HasRes w (adAt B.host.F w z) c →
        ∃ hh : G.phi i v h (prV (E := B.host.E) v z) ∈ v.adicCompletionIntegers B.host.F,
          IsLocalRing.residue (v.adicCompletionIntegers B.host.F) ⟨_, hh⟩ = ρ c := by
  obtain ⟨w, ρ, hu, hw, hz⟩ := exists_prime (G.phi i v h) (phi_one_tmul G i v h)
  refine ⟨w, ?_, ρ, hu, hz⟩
  have hPr := (BasePrimes.primes_ok B X).1
  have h0 : B.fields.conjO ((B.primes X).piG i) ≠ 0 := fun h0 => by
    have := hPr.piG_norm i
    rw [h0, mul_zero] at this
    exact (hPr.g_prime i).ne_zero (Nat.cast_eq_zero.1 this.symm)
  refine (Formalism.L2.Col.mem_divs h0 w).2 ((hw _).2 ?_)
  have := G.sp_pi i v h
  rw [hG, sig_eq] at this
  exact this
end GlobalTheory.Mem.Col2.TC.GLev0
end
end
section
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.UG.P
open Formalism.UG
section Iso
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (σ : E →ₐ[F] E) (J : Matrix n n E)
  (v : HeightOneSpectrum (𝓞 F))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
end Iso
end Formalism.UG.P
end
end
section
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.UG.P
open Formalism.UG
section Adele
variable {F : Type} [Field F] [NumberField F]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
end Adele
end Formalism.UG.P
end
end
section
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.UG.P
open Formalism.UG
section Int
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
end Int
end Formalism.UG.P
end
end
section
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.UG.P
open Formalism.UG
section Int
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
end Int
end Formalism.UG.P
end
end
section
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.UG.P
open Formalism.UG
section Int
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
end Int
end Formalism.UG.P
end
end
section
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.UG.P
open Formalism.UG
section Int
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
end Int
end Formalism.UG.P
end
end
section
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.UG.P
open Formalism.UG
section Iso
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (σ : E →ₐ[F] E) (J : Matrix n n E)
  (v : HeightOneSpectrum (𝓞 F))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
end Iso
end Formalism.UG.P
end
end
section
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.UG.P
open Formalism.UG
section Iso
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (σ : E →ₐ[F] E) (J : Matrix n n E)
  (v : HeightOneSpectrum (𝓞 F))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
end Iso
end Formalism.UG.P
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.LevRead
section Pts
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {hc : CMData F E} {n : ℕ}
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
theorem isPtOf_mul (hQ : ∀ P, P ∉ Q) {g m : GL (Fin n) (AfE F E)} {p : DecoF E n ST SG Q} (hg : IsPtOf hc g p)
    (hm : m ∈ Formalism.L2.Herm.UstdAf hc n) (h1 : ∀ i j, (m : Matrix (Fin n) (Fin n) (AfE F E)) i j ∈ RInt F E)
    (h2 : ∀ i j, ((m⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j ∈ RInt F E)
    (hT : ∀ P ∈ ST, ∀ i j, adAt F P ((m : Matrix (Fin n) (Fin n) (AfE F E)) i j) =
      adAt F P (((1 : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j))
    {h : GLG E n SG} (hh : ∀ w : SG, IsRed w.1 m (h w)) (c : GLQ E n Q) :
    IsPtOf hc (g * m⁻¹) (((1, h, c) : UF E n × GLG E n SG × GLQ E n Q) • p) := by
  refine ⟨mul_mem hg.uni (inv_mem hm), fun z => ?_, fun P v hv i hi => ?_, fun w v hv i => ?_, fun P => absurd P.2 (hQ _)⟩
  · rw [smul_N]
    refine (hg.lat z).trans ((mem_latS_std _).trans (Iff.trans ⟨fun h i => ?_, fun h i => ?_⟩ (mem_latS_std _).symm))
    · have := PtExist.mulVec_int h1 h i
      rwa [_root_.mul_inv_rev, inv_inv, Units.val_mul, ← Matrix.mulVec_mulVec]
    · have := PtExist.mulVec_int h2 h i
      rwa [Matrix.mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_left] at this
  · rw [smul_N] at hv
    have e : adAt F P.1 (Col2.pullV (g * m⁻¹) v i) = adAt F P.1 (Col2.pullV (g * 1⁻¹) v i) := by
      rw [pullV_mul, pullV_mul, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_mul, hT _ P.2]
    rw [e, inv_one, mul_one]
    exact hg.f P v hv i hi
  · rw [smul_N] at hv
    exact hasRes_pullV (hh w) (hg.be w v hv) i
end Pts
end GlobalTheory.Mem.Col2.LevRead
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
theorem lev_iff (hI : I.Ok) {u : B.Word} {Lb : Unit → Submodule (𝓞 B.host.E) (Fin (B.R.N 0) → B.host.E)}
    {U : Unit → Subgroup (GA B (B.R.N 0))} {chi : ∀ β, U β →* ℂˣ} {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
    {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
    (hR : I.Reads u I.mu0 0 (fun _ => ()) Lb U chi y st k) (c : (I.stp u I.mu0 0).Cl) {x m : GA B (B.R.N 0)}
    (hxm : y c * x * k () = y c * k () * m⁻¹) (hm : m ∈ Formalism.L2.Herm.UstdAf B.sp.cm (B.R.N 0))
    (h1 : ∀ i j, (m : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j ∈ RInt B.host.F B.host.E)
    (h2 : ∀ i j, ((m⁻¹ : GA B (B.R.N 0)) : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j ∈
      RInt B.host.F B.host.E)
    (hT : ∀ P ∈ (B.primes X).vT u, ∀ i j, adAt B.host.F P ((m : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j) =
      adAt B.host.F P (((1 : GA B (B.R.N 0)) : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) (AfE B.host.F B.host.E)) i j))
    {h : GLG B.host.E (B.R.N 0) (B.primes X).vGs} (hh : ∀ w : (B.primes X).vGs, IsRed w.1 m (h w : Matrix _ _ _)) :
    x ∈ U () ↔ ∀ w, h w ∈ (colLev I.Ch 0 w).H := by
  have hQ := notMem_twistPrimes_initialTuple I
  set p0 := ((I.stp u I.mu0 0).rep c).1.1 with hp0def
  have hp0 : IsPtOf B.sp.cm (y c * k ()) p0 :=
    (hR.pt c).of_extTo (fun P hP => absurd hP (hQ P)) (Finset.disjoint_right.2 fun {P} hP => absurd hP (hQ P))
  have hq := isPtOf_mul hQ hp0 hm h1 h2 (fun P hP => hT P hP) hh 1
  rw [← hxm] at hq
  rw [hR.lev c x _ hq]
  constructor
  · rintro ⟨κ, hg, he, -⟩
    have hγ : κ.1 = 1 := ufGL_eq_one hg
    have e : ((1, κ.2.1.1, κ.2.2.1) : UF B.host.E (B.R.N 0) × GLG B.host.E (B.R.N 0) (B.primes X).vGs ×
        GLQ B.host.E (B.R.N 0) (QE I.sel (I.tup I.mu0 : Chr B.fields.F B.fields.E B.fields.K))) • p0 =
        ((1, h, 1) : UF B.host.E (B.R.N 0) × GLG B.host.E (B.R.N 0) (B.primes X).vGs ×
        GLQ B.host.E (B.R.N 0) (QE I.sel (I.tup I.mu0 : Chr B.fields.F B.fields.E B.fields.K))) • p0 := by
      rw [← he, ← hγ]
      rfl
    have e2 := eq_of_smul_eq p0 e
    have hmem : (κ.2.1 : GLG B.host.E (B.R.N 0) (B.primes X).vGs) ∈ (colLev I.Ch 0).grp := by
      have h3 := κ.2.1.2
      generalize (κ.2.1 : GLG B.host.E (B.R.N 0) (B.primes X).vGs) = g at h3
      rwa [levelTypePrimes_stepZero_eq_colLev I hI u c.1] at h3
    intro w
    rw [← e2]
    exact hmem w (Set.mem_univ _)
  · intro hmem
    have hmem' : h ∈ (levGAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) 0 c.1).grp := by
      rw [levelTypePrimes_stepZero_eq_colLev I hI u c.1]
      exact fun w _ => hmem w
    refine ⟨(1, ⟨h, hmem'⟩, 1), map_one (ufGL B.host.E (B.R.N 0)), rfl, ?_⟩
    rw [coset0, coset0]
end GlobalTheory.Mem.Col2.TC.GLev0
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
section Generic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
theorem red_inv {w : HeightOneSpectrum (𝓞 E)} {x : GL (Fin n) (AfE F E)} {A A' : GL (Fin n) (𝓞 E ⧸ w.asIdeal)}
    (h : IsRed w x⁻¹ A.1) (h' : IsRed w x A'.1) : A = A'⁻¹ := by
  have h1 := h'.mul h
  rw [mul_inv_cancel] at h1
  exact eq_inv_of_mul_eq_one_right (Units.ext (h1.unique isRed_one))
end Generic
end GlobalTheory.Mem.Col2.TC.GLev0
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
section Level
variable {u : B.Word} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 B.host.F))}
  (S : StepLevel B.host.F B.host.E B.sp.cm.sig (1 : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) B.host.E) T f bad)
  {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
  {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
  (hR : I.Reads u I.mu0 0 (fun _ => ()) (fun _ => S.Lb) (fun _ => S.U) (fun _ => S.chi) y st k)
  (G : GLoc B.host.F B.host.E B.sp.cm.sig B.host.g)
include hR
theorem mem_Uloc (hI : I.Ok) (hG : G.piG = X.piG) (i : Fin 2) (v : HeightOneSpectrum (𝓞 B.host.F))
    (h : (B.host.g i : 𝓞 B.host.F) ∈ v.asIdeal) (x : GL (Fin (B.R.N 0)) (B.host.E ⊗[B.host.F] v.adicCompletion B.host.F))
    (hx : x ∈ levelVL B.sp.cm.sig (1 : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) B.host.E) v S.Lb) :
    x ∈ S.Uloc v ↔ InJ B.R.k B.R.t (B.R.N 0) false (redM B.host.F v (G.mat i v h 1 x)) := by
  obtain ⟨w, hw, ρ, hu, hres⟩ := exists_w G hG i v h
  have hw' : w ∈ (B.primes X).vGs := mem_vGs.2 ⟨i, hw⟩
  obtain ⟨c, -⟩ := hR.onto ()
  have hL := latS_iff (hR.lb ()) h
  obtain ⟨i1, i2, i3⟩ := loc_int hL hx
  choose A hA using fun w' : (B.primes X).vGs => exists_isRed (P := w'.1) (x := (afsplitU v x 1)⁻¹)
    (fun a b => (mem_rInt_iff _ _ _).1 (i2 a b) _) (fun a b => (mem_rInt_iff _ _ _).1 (i3 a b) _)
  have key := lev_iff I hI hR c (loc_comm x (k_triv I S hR h) (y c)) (inv_mem (afsplitU_mem v _ _ x 1 hx.1 (one_mem _))) i2 i3
    (fun P hP => bc_adAt_congr rfl (loc_inv_ne x (under_ne_of_vT u i h hP))) hA
  obtain ⟨A', hA'⟩ := exists_isRed (P := w) (x := afsplitU v x 1) (fun a b => (mem_rInt_iff _ _ _).1 (i1 a b) _)
    (fun a b => (mem_rInt_iff _ _ _).1 (i2 a b) _)
  have e1 : A ⟨w, hw'⟩ = A'⁻¹ := red_inv (hA ⟨w, hw'⟩) hA'
  have e0 : redM B.host.F v (G.mat i v h 1 x) = A'.1.map ρ :=
    (congrArg (fun z => redM B.host.F v (G.mat i v h 1 z)) (afsplit_right1 v x 1)).symm.trans (redM_mat G i h ρ hres hA')
  rw [e0]
  refine (loc_mem_U S hx.1).symm.trans ?_
  refine key.trans (Iff.trans ?_ (inJ_iff ρ (by simp [Ranks.N]) A').symm)
  refine ⟨fun h1 => ?_, fun h1 w' => (mem_colLev_zero I).2 ?_⟩
  · have := (mem_colLev_zero I).1 (h1 ⟨w, hw'⟩)
    rwa [e1, inv_mem_iff] at this
  · by_cases e : w' = ⟨w, hw'⟩
    · subst e
      rwa [e1, inv_mem_iff]
    · have e2 : w'.1.under (𝓞 B.host.F) ≠ v := fun e3 => e (Subtype.ext (vGs_inj (X := X) hw' w'.2 (e3.trans hu.symm)))
      have e3 : A w' = 1 := Units.ext ((hA w').unique (isRed_one.congr rfl (loc_inv_ne x e2).symm))
      rw [e3]
      exact one_mem _
end Level
end GlobalTheory.Mem.Col2.TC.GLev0
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
section Level
variable {u : B.Word} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 B.host.F))}
  (S : StepLevel B.host.F B.host.E B.sp.cm.sig (1 : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) B.host.E) T f bad)
  {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
  {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
  (hR : I.Reads u I.mu0 0 (fun _ => ()) (fun _ => S.Lb) (fun _ => S.U) (fun _ => S.chi) y st k)
  (G : GLoc B.host.F B.host.E B.sp.cm.sig B.host.g)
include hR
theorem exists_glev (hI : I.Ok) (hG : G.piG = X.piG)
    (hψ : ∀ j v h (w : {w // w ∈ (B.primes X).vGs}), w.1.under (𝓞 B.host.F) = v → ∀ n : ℕ,
      G.psi0 j v h (n : kv B.host.F v) = B.embLL (I.Ch.psi0 w (n : 𝓞 B.fields.E ⧸ w.1.asIdeal))) :
    ∃ V : GLev S G B.R.k B.R.t 0 B.R.k (B.R.N 0) false, ∀ j v h, V.fr j v h = 1 := by
  refine ⟨⟨fun _ _ _ => 1, fun i v h x => ?_, fun i v h => mem_Uloc I S hR G hI hG i v h, fun x => ?_, fun x => ?_⟩,
    fun _ _ _ => rfl⟩
  · exact frame_one _ (phi_one_tmul G i v h) (latS_iff (hR.lb ()) h) x
  · obtain ⟨h, h1, h2, h3⟩ := chi_prod I S hR hI x
    rw [h3]
    refine prod_places _ _ fun i v hv => ?_
    obtain ⟨w, hw, ρ, hu, hres⟩ := exists_w G hG i v hv
    refine ⟨w, hw, hu, ?_⟩
    have hw' : w ∈ (B.primes X).vGs := mem_vGs.2 ⟨i, hw⟩
    rw [redM_mat G i hv ρ hres (h2 ⟨w, hw'⟩), lamJ_zero ρ _ _ B.R.k B.R.m B.R.t]
    obtain ⟨n, hn⟩ := exists_natCast hw' (supSum B.R.k (SX B.R.k B.R.m 0) ((h ⟨w, hw'⟩)⁻¹).1)
    rw [← hn, map_natCast ρ, hψ i v hv ⟨w, hw'⟩ hu n, hn, supSum_inv _ (h1 ⟨w, hw'⟩), AddChar.map_neg_eq_inv, map_inv₀, inv_inv]
  · obtain ⟨h, -, -, h3⟩ := chi_prod I S hR hI x
    rw [h3, norm_prod]
    exact Finset.prod_eq_one fun w _ => norm_additiveCharacter_typePrime_eq_one I w _
end Level
end GlobalTheory.Mem.Col2.TC.GLev0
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
theorem solution (hI : I.Ok) {u : B.Word} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 B.host.F))}
    {J : Matrix (Fin (B.R.N 0)) (Fin (B.R.N 0)) B.host.E} (hJ : J = 1) (S : StepLevel B.host.F B.host.E B.sp.cm.sig J T f bad)
    {y : (I.stp u I.mu0 0).Cl → GA B (B.R.N 0)}
    {st : ∀ c, (I.stp u I.mu0 0).Stab c → GL (Fin (B.R.N 0)) B.host.E} {k : Unit → GA B (B.R.N 0)}
    (hR : I.Reads u I.mu0 0 (fun _ => ()) (fun _ => S.Lb) (fun _ => S.U) (fun _ => S.chi) y st k)
    (G : GLoc B.host.F B.host.E B.sp.cm.sig B.host.g) (hG : G.piG = X.piG)
    (hψ : ∀ j v h (w : {w // w ∈ (B.primes X).vGs}), w.1.under (𝓞 B.host.F) = v → ∀ n : ℕ,
      G.psi0 j v h (n : kv B.host.F v) = B.embLL (I.Ch.psi0 w (n : 𝓞 B.fields.E ⧸ w.1.asIdeal))) :
    ∃ V : GLev S G B.R.k B.R.t 0 B.R.k (B.R.N 0) false, ∀ j v h, V.fr j v h = 1 := by
  subst hJ
  exact exists_glev I S hR G hI hG hψ
