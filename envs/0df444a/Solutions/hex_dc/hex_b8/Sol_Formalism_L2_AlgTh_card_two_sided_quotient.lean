-- Prove2me | solution 1 for Formalism.L2.AlgTh.card_two_sided_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:14:39.695436+00:00
-- url     : https://prove2.me/submissions/0e90baa9-0721-4cb2-90cf-c61d945e1ff8

import Definitions.hex_9e.hex_a5.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KernelIndexForm
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Definitions.hex_c1.hex_17.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_CardTwoSidedQuotient
import Theorems.hex_60.hex_12.Thm_Formalism_L2_AlgTh_KerA_card_SA_SB
import Theorems.hex_a1.hex_32.Thm_Formalism_L2_Ker_heisHyp_of
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec
import Theorems.hex_3f.hex_6d.Thm_Formalism_L2_Th1_H_semicharacterBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (IsReps Sesq altE dualLat semicharacterBasic)
open Formalism.L2.Col (Fields Sp HomE IsSdLat)
open Formalism.L2.Ker (Amb VCx LamC BC AC HV alV repsOf brk SplitHyp)
namespace Formalism.L2.AlgTh
theorem _root_.solution : CardSAB := by
  intro X A a b S N N' c hN hN' hLa hc
  obtain ⟨-, -, -, -, hall⟩ := Formalism.L2.Ker.heisHyp_of A a b S hLa
  obtain ⟨-, hcc⟩ := hall N N' hN hN'
  obtain ⟨hsplit, hi1, hi2, -⟩ := hcc c hc
  exact KerA.card_SA_SB _ _ _ _ _ hsplit _ _ (Formalism.L2.Ker.repsOf_spec _ _ hi1) (Formalism.L2.Ker.repsOf_spec _ _ hi2)
end Formalism.L2.AlgTh
