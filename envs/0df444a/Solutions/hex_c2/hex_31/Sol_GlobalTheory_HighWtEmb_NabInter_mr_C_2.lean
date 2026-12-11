-- Prove2me | solution 2 for GlobalTheory.HighWtEmb.NabInter.mr_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T21:02:28.196923+00:00
-- url     : https://prove2.me/submissions/b6658800-f2bd-4058-91cb-e8f18c0ed443

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_b1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualWeylProductSpanOfFactorwiseDualWeyl
import Theorems.hex_11.hex_b9.Thm_GlobalTheory_HighWtEmb_NabInter_mr_monomial
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWtEmb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HighWtEmb GlobalTheory.HighWtEmb.NabInter
variable {k : Type} [Field k]
variable {σ A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (L : A →ₗ[k] B)
namespace GlobalTheory.HighWtEmb.NabInter
theorem _root_.solution (a : A) : mr L (C a : MvPolynomial σ A) = C (L a) := mr_monomial L 0 a
end GlobalTheory.HighWtEmb.NabInter
