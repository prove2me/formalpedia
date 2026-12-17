-- Prove2me | solution 1 for GlobalTheory.T.divisor_relation_integral_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:42:40.419154+00:00
-- url     : https://prove2.me/submissions/86e2323b-e22c-43b7-8f3e-9ddf712dc20b

import Mathlib
import Definitions.hex_ab.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorRelationIntegralScaling
import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_88.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorRelationIntegralScalingStatement
import Theorems.hex_90.hex_4c.Thm_GlobalTheory_ShFam_PolDat_exists_intRel_bd_ab_roots
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} {Φ : s.Flag} {hm : ∀ k, Mets (Φ.C k) (cxSt D.what₂.LL)} {h0 : RefMets Φ} (P : PolDat s Φ hm h0) (k : s.Comp), ∃ (d : ℕ) (kb ka : ℤ) (kx : DV.Rt D.what₂.Tau N → ℤ), 0 < d ∧ (kb : ℝ) = d ∧ (ka : ℝ) = d * (((P.ab k).n : ℕ) : ℝ)⁻¹ ∧ (∀ x, (kx x : ℝ) = d * P.dir x.1 x.2) ∧ kb • P.bd k + ka • (P.ab k).D + ∑ x, kx x • divOf (Φ.C k) (rootExp S x) = 0 := by
  first | exact @GlobalTheory.ShFam.PolDat.exists_intRel_bd_ab_roots | exact GlobalTheory.ShFam.PolDat.exists_intRel_bd_ab_roots | (intros; apply GlobalTheory.ShFam.PolDat.exists_intRel_bd_ab_roots <;> assumption)
end _root_.GlobalTheory.T
