-- Prove2me | solution 1 for GlobalTheory.TopExt.frM_iC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:37:24.04732+00:00
-- url     : https://prove2.me/submissions/bee095b1-5440-4b27-856a-83350d0ae316

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
import Theorems.hex_48.hex_ea.Thm_GlobalTheory_TopExt_ixE_inl
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
namespace GlobalTheory.TopExt
theorem _root_.solution (d : HermitianOrthogonalExtensionData A B 1 1) (f) (i k) : frM d f i (Formalism.L2.Col.Br.iC d.rank.symm k) = (emb d * f) i k := by
  rw [← ixE_inl, frM, Matrix.submatrix_apply, Equiv.symm_apply_apply]; rfl
end GlobalTheory.TopExt
