-- Prove2me | solution 1 for GlobalTheory.HeckeKeepsGood.heckeKeeps
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:11:15.947554+00:00
-- url     : https://prove2.me/submissions/e35ad5af-1afe-45d8-9a30-fba22c0a5a81

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_65.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalOperatorCommuteLevelFiniteGroup
import Theorems.hex_33.hex_8d.Thm_GlobalTheory_HeckeKeepsGood_hasType_heckeLin
import Theorems.hex_ed.hex_69.Thm_GlobalTheory_HeckeKeepsGood_not_mem_of_offS
import Theorems.hex_21.hex_74.Thm_GlobalTheory_HeckeKeepsGood_sep_of_offS
import Theorems.hex_4f.hex_0f.Thm_GlobalTheory_HeckeKeepsGood_sphericalOperator_commute_levelFiniteGroup
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_4a.hex_1c.Thm_GlobalTheory_SphericalOps_isMultMap_heckeOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeKeepsGood
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.GoodReductionModelReading
variable {D : D7}
variable {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}
variable {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
  {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))} {P : HeightOneSpectrum (𝓞 D.host.E)} {d : List ℤ} {R : Finset (GA D V)}
theorem solution : ∀ D : Formalism.BasicNotions.D7, GlobalTheory.HeckeOrthSum.HeckeKeeps D := by
  intro D θ _ pb Pg hPg pl _ red ψ _ om _ Sb hSb j _ _ hj M β hβ P d R hR T hT
  obtain ⟨Λ, a, hB⟩ := hβ
  have hO : OffS D Sb P := by
    obtain ⟨_, _, _, _, h, -⟩ := hR
    exact h
  have hN : ((((D.host.g 0 * D.host.g 1) ^ a : ℕ)) : 𝓞 D.host.E) ∉ P.asIdeal := fun h =>
    not_mem_of_offS hSb hO (P.isPrime.mem_of_pow_mem a (by rwa [Nat.cast_pow] at h))
  have hPP : ∀ PP, PP ∈ (levelDatumAtBasePrime (D.sp.W j) Pg ψ).Pg ∨ PP ∈ (levelDatumAtBasePrime (D.sp.W j) Pg ψ).Q → PP ≠ P ∧ ¬ IsConjPl PP P := by
    rintro PP (h | h)
    · exact sep_of_offS hSb hO hPg h
    · exact absurd h (Finset.notMem_empty _)
  have hT1 := (GlobalTheory.MultMem.mem_mult_iff ..).1 hT.1
  refine ⟨(GlobalTheory.MultMem.mem_mult_iff ..).2 (GlobalTheory.SphericalOps.isMultMap_heckeOn hT1 (fun k hk => ?_)
    fun v => hasType_heckeLin hB hN hPP hR (hT1.lev v)), ?_⟩
  · obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, hc⟩ := hR
    exact (hc.1 k hk).1
  have hT2 : postOn M (eGoodOp (D.sp.W j) hj β ψ pl red om) T = T := sub_eq_zero.1 hT.2
  refine sub_eq_zero.2 (MultilinearMap.ext fun v => ?_)
  have h3 : eGoodOp (D.sp.W j) hj β ψ pl red om (T v) = T v := congrArg (fun U : MMap M => U v) hT2
  show eGoodOp (D.sp.W j) hj β ψ pl red om (heckeLin _ R (T v)) = heckeLin _ R (T v)
  conv_rhs => rw [← h3]
  unfold eGoodOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  exact sphericalOperator_commute_levelFiniteGroup hB hN hPP hR (hT1.lev v) x
