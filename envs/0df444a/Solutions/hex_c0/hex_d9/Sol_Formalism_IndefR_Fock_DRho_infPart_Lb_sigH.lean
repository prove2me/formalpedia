-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.infPart_Lb_sigH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:25:43.282489+00:00
-- url     : https://prove2.me/submissions/87fe0cfc-5930-4ab7-8a71-2f9c6ee69e82

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_f7.hex_2d.Thm_Formalism_IndefR_Fock_DRho_Lb_apply
import Theorems.hex_8f.hex_b6.Thm_Formalism_IndefR_Fock_DRho_sigH_apply
import Theorems.hex_2c.hex_f4.Thm_Formalism_IndefR_Eqv_splitEquiv_apply
import Theorems.hex_50.hex_13.Thm_Formalism_IndefR_Eqv_splitEquiv_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution (c : Mx D m n) (i : Fin m) (j : Fin n) :
    infPart D (Lb D m n (sigH D m n c) i j) = infPart D (c i j) := by
  rw [Lb_apply, infPart_emb, ← Eqv.splitEquiv_symm, RingEquiv.symm_apply_eq]
  funext ρ
  rw [Eqv.splitEquiv_apply, sigH_apply]
end Formalism.IndefR.Fock.DRho
