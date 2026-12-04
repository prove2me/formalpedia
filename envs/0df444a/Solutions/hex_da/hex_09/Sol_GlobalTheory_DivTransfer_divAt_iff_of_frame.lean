-- Prove2me | solution 1 for GlobalTheory.DivTransfer.divAt_iff_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:21.275839+00:00
-- url     : https://prove2.me/submissions/58cf22fe-da5b-4c7c-bfdc-c31fee4e7044

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
import Theorems.hex_56.hex_ad.Thm_GlobalTheory_DivTransfer_locBasis_iff
import Theorems.hex_78.hex_97.Thm_GlobalTheory_DivTransfer_basis_iff_locBasis
import Theorems.hex_1e.hex_07.Thm_GlobalTheory_DivTransfer_hasDiv_iff
import Theorems.hex_48.hex_04.Thm_GlobalTheory_DivTransfer_valued_unif
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_6d.hex_16.Thm_GlobalTheory_LFun_compAt_incA
import Theorems.hex_73.hex_09.Thm_GlobalTheory_LFun_compAt_singleAt
import Theorems.hex_7f.hex_f6.Thm_GlobalTheory_LFun_finPart_of_isPrimeIdem
import Theorems.hex_4d.hex_4a.Thm_GlobalTheory_LFun_mem_intAE_iff_compAt
import Theorems.hex_d9.hex_58.Thm_GlobalTheory_LFun_singleAt_mem_intAE
import Theorems.hex_44.hex_85.Thm_GlobalTheory_LFun_singleAt_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open GlobalTheory GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DivTransfer
theorem _root_.solution {D : D7} (V : HSp D) {P : HeightOneSpectrum (𝓞 D.host.E)} {e f : AE D} {ϖ : 𝓞 D.host.E}
    (d : List ℤ) (hef : IsPrimeIdem P e f) (h1 : ϖ ∈ P.asIdeal) (h2 : ϖ ∉ P.asIdeal ^ 2)
    {N N' X : Matrix (Fin V.rank) (Fin V.rank) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E)} (hN : N * N' = 1)
    (hL : ∀ y, y ∈ latHat D.host.F D.host.E (L0c D V) ↔ IntVec (N'.mulVec y)) {α : GA D V}
    (hα : finMat D.sp.cm.sig V.gram α = N * X * N') {g : GL (Fin V.rank) (P.adicCompletion D.host.E)}
    (hX : X.map (GlobalTheory.LFun.compAt D.host.F P) = g.1) :
    DivAt V e (ϖ : D.host.E) d α ↔ d.length = V.rank ∧ HasDiv (Ov D.host.E P) d g := by
  have hϖ := valued_unif h1 h2
  have h0 : algebraMap D.host.E (P.adicCompletion D.host.E) (ϖ : D.host.E) ≠ 0 := fun h => by
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have key := basis_iff_locBasis (GlobalTheory.LFun.compAt D.host.F P) (GlobalTheory.LFun.singleAt D.host.F P) (GlobalTheory.LFun.compAt_singleAt P)
    (ε := finPart D e) (fun y => by rw [GlobalTheory.LFun.finPart_of_isPrimeIdem hef, GlobalTheory.LFun.singleAt_mul, one_mul])
    (I := (· ∈ intAE D)) (O := Ov D.host.E P) (fun y hy => (GlobalTheory.LFun.mem_intAE_iff_compAt y).1 hy P)
    (fun x => GlobalTheory.LFun.singleAt_mem_intAE) (Λ := (· ∈ Formalism.L2.NTheta.LamHat V))
    (X := X) hN hL (fun i => finPart D (incA D ((ϖ : D.host.E) ^ (d.getD i.1 0))))
  have ht : (fun i : Fin V.rank => GlobalTheory.LFun.compAt D.host.F P (finPart D (incA D ((ϖ : D.host.E) ^ (d.getD i.1 0))))) =
      fun i : Fin V.rank => algebraMap D.host.E (P.adicCompletion D.host.E) (ϖ : D.host.E) ^ d.getD i.1 0 :=
    funext fun i => by rw [GlobalTheory.LFun.compAt_incA, map_zpow₀]
  rw [← hα] at key
  replace key := key.trans (by rw [hX, ht, locBasis_iff _ fun i => zpow_ne_zero _ h0])
  unfold DivAt IntVec
  exact and_congr Iff.rfl (key.trans (hasDiv_iff P hϖ d g).symm)
end GlobalTheory.DivTransfer
