-- Prove2me | solution 1 for Formalism.IndefR.principalLevelFrame.LN_le_Minf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:32:18.710246+00:00
-- url     : https://prove2.me/submissions/c643c362-01d9-47d0-bd0b-167373a6a042

import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_42.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_FixNLeMulRight
import Definitions.hex_af.hex_c2.Def_Formalism_LocalToGlobal_IndefiniteReal_CompZeroOfOrth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostD'
variable {D : Formalism.BasicNotions.D7} {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ} {Sp : D.what₂.Tau → SPar}
variable {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
variable {P : RowPsi V n} {M : Mult.DSModel V Sp}
namespace Formalism.IndefR.principalLevelFrame
theorem _root_.solution (N : ℕ) : LN θ P M N ≤ Minf θ P M := le_iSup (LN θ P M) N
end Formalism.IndefR.principalLevelFrame
