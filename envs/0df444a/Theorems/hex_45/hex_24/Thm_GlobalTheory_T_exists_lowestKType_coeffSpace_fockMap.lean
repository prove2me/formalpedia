-- Prove2me | Theorems.hex_45.hex_24.Thm_GlobalTheory_T_exists_lowestKType_coeffSpace_fockMap
-- name    : GlobalTheory.T.exists_lowestKType_coeffSpace_fockMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:18:43.005241+00:00
-- url     : https://prove2.me/theorems/452453c0-51bf-52a3-b03f-2a668928e958
-- title:
--   T: exists lowest KType coeff Space fock Map
-- statement:
--   The T construction uses the exists lowest KType coeff Space fock Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLowestKTypeCoeffSpaceFockMapStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLowestKTypeCoeffSpaceFockMapStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLowestKTypeCoeffSpaceFockMap
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_2c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLowestKTypeCoeffSpaceFockMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_lowestKType_coeffSpace_fockMap : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → R.thP_ωP → R.thP_vP → R.ex_ioP := by sorry
