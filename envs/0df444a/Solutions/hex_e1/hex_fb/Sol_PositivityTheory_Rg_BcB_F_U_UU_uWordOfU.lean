-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.U.UU.uWordOfU
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:38:19.547121+00:00
-- url     : https://prove2.me/submissions/2a27620b-2026-4b68-9bcf-a3491bcab59e

import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Definitions.hex_2a.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphStarU
import Definitions.hex_96.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphericalHeckeUnitary_PuSphHecke
import Theorems.hex_56.hex_7a.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_lpow
import Theorems.hex_d4.hex_a2.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_opprod
import Theorems.hex_86.hex_89.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_prod
import Theorems.hex_63.hex_b4.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_sph_hecke
import Theorems.hex_46.hex_53.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_sph_off
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.U PositivityTheory.Rg.BcB.F.U.UU
open PositivityTheory.Rg.BcB.F.Eig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution : DiagAlg → LocAlg → SphOne → CompUnit → SphStarU → UWord := by
  intro hD hL h1 hC hS E _ _ _ hE n S lam K' F B g R hB hg k l hl
  have hT : IsTest (KL n) K' (fam B K' g k l) := by
    refine ⟨fun w => ?_, ?_⟩
    · by_cases hw : w ∈ B
      · rw [fam, if_pos hw]
        exact (pu_lpow hL w (K' w) (hB.2.1.1 w) (g w) (hg w hw) (SmIrr.triv _) k).1
      · rw [fam, if_neg hw, hB.2.2 w hw]
        exact pu_sph_hecke hL hB l hl w hw
    · rw [Filter.eventually_cofinite]
      refine (B ∪ pu_pls l).finite_toSet.subset fun w hw => ?_
      by_contra hc
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or] at hc
      exact hw (by rw [fam, if_neg hc.1, pu_sph_off l w hc.2])
  refine ⟨hT, fun hreg => ?_⟩
  have hloc : ∀ i, ∀ w ∈ B, locOp (F.σ i w) (K' w) (fam B K' g k l w) = locOp (F.σ i w) (K' w) (g w) ^ k :=
    fun i w hw => by
      rw [fam, if_pos hw]
      exact (pu_lpow hL w (K' w) (hB.2.1.1 w) (g w) (hg w hw) (F.σ i w) k).2
  have e1 := R.tr k _ hT hloc
  rw [F.tf _ hT hreg] at e1
  have e2 : (fun i => (l.map fun x => x.p F i).prod) = (fun _ => UGen.sc l) * fun i =>
      ∏ᶠ w ∈ S \ ↑B, twTr (F.σ i w).ρ (KL n w) (KL n w) (fam B K' g k l w) LinearMap.id := by
    funext i
    rw [Pi.mul_apply, pu_prod hL h1 hC hS hE hB i l hl]
    congr 1
    exact finprod_mem_congr rfl fun w hw => by rw [fam, if_neg (show w ∉ B from hw.2)]
  rw [pu_opprod hD R l, e2, (hD F.ι R.d R.blk (fun _ => UGen.sc l) _ 0).1, (hD F.ι R.d R.blk 0 0 (UGen.sc l)).2.2.1,
    smul_mul_assoc, one_mul, mul_smul_comm, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, e1]
