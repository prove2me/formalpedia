-- Prove2me | solution 1 for GlobalTheory.SplitCharTrivial.cut_rf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:58:17.204203+00:00
-- url     : https://prove2.me/submissions/006fce1c-c0c1-45e0-9293-f7628287c30b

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
import Theorems.hex_0d.hex_0c.Thm_GlobalTheory_SplitCharTrivial_cut_val
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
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
open GlobalTheory GlobalTheory.SplitCharTrivial
open Filter Topology
open scoped TensorProduct Matrix
open Formalism.UG GlobalTheory.UnRep.SplitRep
variable {A : Type} [CommRing A] {n : ℕ} (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A)
namespace GlobalTheory.SplitCharTrivial
theorem _root_.solution (P : Matrix (Fin n) (Fin n) A) (hP : P * P = P) (hJ : cT σ P * J = J * P) (ε : A) (hε : ε * ε = ε)
    (hσ : σ ε = ε) (a : A) (ha : a * σ a = 1) :
    cut σ J ε hε hσ (rf σ J P hP hJ a ha) = rf σ J P hP hJ (1 + ε * (a - 1)) (norm_cut σ ε hε hσ a ha) := by
  refine Subtype.ext (Units.ext ((cut_val σ J ε hε hσ _).trans ?_))
  change 1 + ε • (1 + (a - 1) • P - 1) = 1 + (1 + ε * (a - 1) - 1) • P
  rw [add_sub_cancel_left, add_sub_cancel_left, smul_smul]
end GlobalTheory.SplitCharTrivial
