-- Prove2me | solution 1 for GlobalTheory.drows_eq_and_d0_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:32:56.134417+00:00
-- url     : https://prove2.me/submissions/26310908-4b70-46a0-b507-a5fe2d900698

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_50.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowSideCardEqOfCoord
import Theorems.hex_3c.hex_94.Thm_GlobalTheory_rowSide_card_eq_of_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (P0 : Subgroup G) (ψ0 : P0 →* D.what₂.LLˣ) (Ps : Subgroup G) (ψs : Ps →* D.what₂.LLˣ) (Zs : DefSub A.fam.amb) (S0 : IndefData (A.side P0 ψ0 Zs)) (S1 : IndefData (A.side Ps ψs Zs)) (X0 : BaseLevelRowSide D) (Dc : DefCols (A.side Ps ψs Zs)) (I : DivisionCompatibilityData D A P0 ψ0 Ps ψs Zs S0 S1 X0 Dc), D.what₂.Drows = S1.D ∧ D.what₂.D0 = S0.D := by
  intro D G _ _ Pl0 T A P0 ψ0 Ps ψs Zs S0 S1 X0 Dc I
  exact ⟨rowSide_card_eq_of_coord (RowSide.sharp D) D.what₂.onb I.eRR,
    rowSide_card_eq_of_coord X0.s D.what₂.onb0 I.eRR0⟩
end GlobalTheory
