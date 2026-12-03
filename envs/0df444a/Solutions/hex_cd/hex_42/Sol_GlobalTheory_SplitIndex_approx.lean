-- Prove2me | solution 1 for GlobalTheory.SplitIndex.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:28.514154+00:00
-- url     : https://prove2.me/submissions/9ecb9da5-28ec-4e9b-bb76-8059e2784570

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeNotDvdRelIndexSplitPlace
import Theorems.hex_cf.hex_b0.Thm_GlobalTheory_SplitIndex_tmul_split
import Theorems.hex_4e.hex_05.Thm_GlobalTheory_SplitIndex_map_add_nsmul
import Theorems.hex_30.hex_bd.Thm_GlobalTheory_SplitIndex_zero_eq_map_add_nsmul_zero
import Theorems.hex_e7.hex_da.Thm_GlobalTheory_SplitIndex_add_nsmul_residue_add
import Theorems.hex_1b.hex_1f.Thm_GlobalTheory_SplitIndex_neg_nsmul_residue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat
import Theorems.hex_bf.hex_76.Thm_GlobalTheory_FinWeil_coe_sgO
import Theorems.hex_d6.hex_3d.Thm_GlobalTheory_LatFinMod_add_nsmul_residue_add
import Theorems.hex_ee.hex_4e.Thm_GlobalTheory_LatFinMod_neg_nsmul_residue
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_NormSum_AdLattice_star_eq_conj
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitIndex
open GlobalTheory.SplitScalar
variable {D : D7}
namespace GlobalTheory.SplitIndex
theorem _root_.solution {k : ℕ} (hk : 0 < k) {z : Af D.host.F ⊗[D.host.F] D.host.E} (hz : z ∈ intAE D) :
    ∃ (r : 𝓞 D.host.E) (s : AE D), finPart D s ∈ intAE D ∧ finPart D (cA D s) ∈ intAE D ∧
      z = finPart D (incA D (r : D.host.E) + k • s) := by
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨α, hα, t, rfl⟩ := hw
    obtain ⟨x, β, hβ, hx⟩ := (GlobalTheory.AdLat.strong_approximation_mod_nat D.host.F k hk).2 α hα
    refine ⟨algebraMap (𝓞 D.host.F) (𝓞 D.host.E) x * t, pairA D.host.F 0 β ⊗ₜ[D.host.F] (t : D.host.E),
      AddSubgroup.subset_closure ⟨β, hβ, t, rfl⟩,
      AddSubgroup.subset_closure ⟨β, hβ, GlobalTheory.FinWeil.sgO D t, ?_⟩, ?_⟩
    · rw [GlobalTheory.FinWeil.coe_sgO, ← GlobalTheory.SplitIdem.star_eq_conj]
      rfl
    · rw [hx]
      refine Eq.trans ?_ (map_add_nsmul (finPart D) k _ _).symm
      exact tmul_split β (x : D.host.F) k (t : D.host.E)
  | zero => exact ⟨0, 0, by rw [RingHom.map_zero]; exact zero_mem _,
      by rw [RingHom.map_zero, RingHom.map_zero]; exact zero_mem _,
      zero_eq_map_add_nsmul_zero (incA D) (finPart D) k⟩
  | add x x' _ _ h h' =>
    obtain ⟨r, s, h1, h2, rfl⟩ := h
    obtain ⟨r', s', h1', h2', rfl⟩ := h'
    refine ⟨r + r', s + s', by rw [RingHom.map_add]; exact add_mem h1 h1',
      by rw [RingHom.map_add, RingHom.map_add]; exact add_mem h2 h2', ?_⟩
    exact add_nsmul_residue_add (incA D) (finPart D) k _ _ s s'
  | neg x _ h =>
    obtain ⟨r, s, h1, h2, rfl⟩ := h
    refine ⟨-r, -s, by rw [RingHom.map_neg]; exact neg_mem h1,
      by rw [RingHom.map_neg, RingHom.map_neg]; exact neg_mem h2, ?_⟩
    exact neg_nsmul_residue (incA D) (finPart D) k _ s
end GlobalTheory.SplitIndex
