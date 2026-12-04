-- Prove2me | solution 1 for GlobalTheory.SplitCharTrivial.eq_one_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:56:28.897729+00:00
-- url     : https://prove2.me/submissions/dc0a89cf-bd1c-4751-99c8-7d92990afb31

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_10.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NormOneApproximationAtLevelPrimes
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_SplitCharTrivial_exists_seq
import Theorems.hex_50.hex_f6.Thm_GlobalTheory_SplitCharTrivial_mt_cutA
import Theorems.hex_08.hex_3a.Thm_GlobalTheory_SplitCharTrivial_cutA_mul
import Theorems.hex_49.hex_33.Thm_GlobalTheory_SplitCharTrivial_eq_one_of_idem
import Theorems.hex_80.hex_c5.Thm_GlobalTheory_SplitCharTrivial_tendsto_scal
import Theorems.hex_3a.hex_f6.Thm_GlobalTheory_SplitCharTrivial_rfA_mem
import Theorems.hex_94.hex_0b.Thm_GlobalTheory_SplitCharTrivial_cutA_rfA
import Theorems.hex_7c.hex_19.Thm_GlobalTheory_SplitCharTrivial_tendsto_rfA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_0b.hex_be.Thm_GlobalTheory_IdemModTwo_cA_fj
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitCharTrivial
open Filter Topology
open scoped TensorProduct Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IdemModTwo GlobalTheory.Member GlobalTheory.UnRep GlobalTheory.UnitarySplit
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {P : Matrix (Fin V.rank) (Fin V.rank) D.host.E} (hP : P * P = P)
  (hJ : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) P * V.gram = V.gram * P)
namespace GlobalTheory.SplitCharTrivial
theorem _root_.solution {ν : GA D V →* Circle} (hν : Continuous ν) (hq : ∀ γ ∈ GQ V, ν γ = 1)
    (hs : ∀ e, IsSplitIdem D e → ∀ g, SuppAt e V g → ν g = 1) {u : D.host.E} (hu : u * cF D u = 1) :
    ν (pInf V (rfA hP hJ _ (norm_incA hu))) = 1 := by
  obtain ⟨-, -, -, -, c2, -, c1, -⟩ := GlobalTheory.Member.latHat_eq_hat_and_gram D V
  obtain ⟨w, e, hw, he, t1, t2⟩ := exists_seq (cF D) c2 c1 u hu
  have hε : ∀ k, fj D (e k) * fj D (e k) = fj D (e k) := fun k => by rw [← map_mul, (he k).1]
  have hε' : ∀ k, (1 - fj D (e k)) * (1 - fj D (e k)) = 1 - fj D (e k) := fun k => by linear_combination hε k
  have hσ' : ∀ k, cA D (1 - fj D (e k)) = 1 - fj D (e k) := fun k => by rw [map_sub, map_one, cA_fj]
  have n1 := fun k => norm_cut (cA D) _ (hε' k) (hσ' k) _ (norm_incA (hw k))
  have h1 : ∀ k, ν (rfA hP hJ _ (n1 k)) = 1 := fun k => by
    have a1 := hq _ (rfA_mem hP hJ (hw k))
    rw [← cutA_mul V _ (hε k) (cA_fj D _) (hε' k) (hσ' k) (rfA _ _ _ _), map_mul,
      eq_one_of_idem hs (e k) (he k).1 (he k).2.1 (he k).2.2 _
        (by rw [mt_cutA, add_sub_cancel_left, smul_smul, hε]), one_mul, cutA_rfA] at a1
    exact a1
  have t : Tendsto (fun k => 1 + (1 - fj D (e k)) * (incA D (w k) - 1)) atTop
      (𝓝 (1 + (1 - fj D 1) * (incA D u - 1))) := tendsto_scal t1 t2
  have t' := (hν.tendsto _).comp
    (tendsto_rfA hP hJ n1 (norm_cut (cA D) _ idem_inf conj_inf _ (norm_incA hu)) t)
  rw [pInf, cutA_rfA]
  exact tendsto_nhds_unique t' (tendsto_const_nhds.congr fun k => (h1 k).symm)
end GlobalTheory.SplitCharTrivial
