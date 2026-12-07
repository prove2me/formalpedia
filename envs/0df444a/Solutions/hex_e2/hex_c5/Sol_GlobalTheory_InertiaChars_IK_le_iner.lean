-- Prove2me | solution 1 for GlobalTheory.InertiaChars.IK_le_iner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:26:14.95382+00:00
-- url     : https://prove2.me/submissions/7ae5f114-9bf6-47ca-9667-fb71cf486605

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_ad.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfPolyPow
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InerDecomp
import Definitions.hex_f7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootsOfUnityCharacterHom
import Definitions.hex_97.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExtendCharacterTrivialOnNormal
import Definitions.hex_05.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughOfPoly
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
import Definitions.hex_43.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqOfMemDpcris
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_15.hex_45.Thm_GlobalTheory_BKGal_UnitModel_fix_Kur


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
noncomputable section
open GlobalTheory GlobalTheory.InertiaChars
namespace GlobalTheory.InertiaChars
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K K' : FinExt l) (h : K.1 ≤ K'.1) (hN : (GKin h).Normal) (hF : (GKin h).FiniteIndex) (hS : ∀ (g : ↥(GK K)) (c : ↥(K0 K')), ∃ c' : ↥(K0 K'), (P.PD K).actB g (algebraMap ↥(K0 K') P.R.B c) = algebraMap ↥(K0 K') P.R.B c'), IK K ≤ (pc P h hN hF hS).Iner := by
  intro l _ P K K' h hN hF hS g hg c
  have hfix := GlobalTheory.BKGal.UnitModel.fix_Kur hg
  have hc : (c : Om l) ∈ MaximalUnramifiedExtension l := (IntermediateField.mem_inf.1 c.2).2
  show (P.PD K).actB g (algebraMap ↥(K0 K') P.R.B c) = algebraMap ↥(K0 K') P.R.B c
  rw [P.PD_actB]
  exact P.actQ_Kur (g : GQ l) ⟨c, hc⟩ ⟨c, hc⟩ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hfix c hc)
end GlobalTheory.InertiaChars
