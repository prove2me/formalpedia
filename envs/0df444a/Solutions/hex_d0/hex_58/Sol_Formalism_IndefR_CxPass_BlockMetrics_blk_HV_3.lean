-- Prove2me | solution 3 for Formalism.IndefR.CxPass.BlockMetrics.blk_HV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:59:13.947272+00:00
-- url     : https://prove2.me/submissions/0f81f5a0-c7f4-4fc3-93e6-0115aa77cd10

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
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
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
theorem solution (B : BlockDat K G Pl0) (X : Finset (G → K)) (P : Subgroup G) (ψ : P →* Kˣ) :
    B.HV ⟨X, P, ψ⟩ = (Nat.card P : K)⁻¹ • ((B.vE ⟨X, P, ψ⟩)ᴴ * B.S.H * B.vE ⟨X, P, ψ⟩) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold B.vE; try unfold B.S.H; first | rfl | omega | ring | norm_num | simp_all | grind)
