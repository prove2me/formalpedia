-- Prove2me | solution 1 for GlobalTheory.SplitIndex.core_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:30.358684+00:00
-- url     : https://prove2.me/submissions/e3c218c2-c513-4b50-94d5-a2ff6ed7f9bf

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
import Theorems.hex_e1.hex_cd.Thm_GlobalTheory_SplitIndex_core_mem
import Theorems.hex_9e.hex_97.Thm_GlobalTheory_SplitIndex_wachExpansion_smul_compatible
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution {O A M : Type} [CommRing O] [CommRing A] [AddCommGroup M] [Module A M] (ι : O →+* A)
    (Λ : AddSubgroup M) (p : A → Prop) (hΛ : ∀ a, p a → ∀ u ∈ Λ, a • u ∈ Λ) (hι : ∀ r, p (ι r)) (q : ℕ) (x : M)
    (hx : q • x ∈ Λ) (e f s s' : A) (he : p e) (hs : p s) (hs' : p s') (hee : e * e = e) (hef : e * f = 0)
    (r r' : O) (h1 : (e - (ι r + q • s)) * e = 0) (h2 : (f - (ι r' + q • s')) * e = 0)
    (hP : ∀ P : Ideal O, P.IsMaximal → (q : O) ∈ P → r' ∈ P → r ∈ P) : e • x ∈ Λ := by
  have hqe : e • q • x ∈ Λ := hΛ e he _ hx
  refine core_mem ι Λ (fun a => hΛ _ (hι a)) q (e • x) (by rw [smul_comm]; exact hqe) r r' ?_ ?_ hP
  · rw [map_sub, map_one, sub_smul, one_smul, wachExpansion_smul_compatible q e e _ s x h1, hee, sub_sub_cancel]
    exact hΛ s hs _ hqe
  · rw [wachExpansion_smul_compatible q e f _ s' x h2, mul_comm, hef, zero_smul, zero_sub]
    exact neg_mem (hΛ _ hs' _ hqe)
end GlobalTheory.SplitIndex
