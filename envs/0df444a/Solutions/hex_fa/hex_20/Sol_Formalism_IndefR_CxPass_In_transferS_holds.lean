-- Prove2me | solution 1 for Formalism.IndefR.CxPass.In.transferS_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:39:32.534884+00:00
-- url     : https://prove2.me/submissions/371c7ffe-2d6e-4d0d-89df-a771b626327b

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_b3.hex_23.Thm_P2M_Formalism_IndefR_CxPass_BlockMetrics_quot_transfer__ccf423cc79fc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
namespace Formalism.IndefR.CxPass.In
theorem _root_.solution : TransferS (K := K) (G := G) (Pl0 := Pl0) := by
  exact fun B v0 hv0 s h X hX P ψ Z hZ J hJ v x y => BlockMetrics.quot_transfer' B hv0 h X hX P ψ Z hZ J hJ v x y
end Formalism.IndefR.CxPass.In
