-- Prove2me | Theorems.hex_09.hex_e6.Thm_GlobalTheory_VacNonzeroReal_decomp_WO
-- name    : GlobalTheory.VacNonzeroReal.decomp_WO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:51:58.485052+00:00
-- url     : https://prove2.me/theorems/09e60675-ebc6-5d90-aff4-baa8c45b8fc2
-- title:
--   Vac Nonzero Real: decomp WO
-- statement:
--   The Vac Nonzero Real construction uses the decomp WO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePartZeroNeOfIsVacuumOrientedModel.lean#L101-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePartZeroNeOfIsVacuumOrientedModel.lean#L101-L117

import Mathlib
import Definitions.hex_dc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramAtPosDef
import Definitions.hex_c3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeCharMulInv
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePartZeroNeOfIsVacuumOrientedModel
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.VacNonzeroReal
variable {D : D7}

theorem GlobalTheory.VacNonzeroReal.decomp_WO {S T : HSp D} (U : AddSubgroup (WO S T)) (hU : IsOpen (U : Set (WO S T))) (w : WO S T) :
    ∃ γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E, ∃ u ∈ U, u.map (infPart D) = 0 ∧
      ∃ r : WO S T, r.map (finPart D) = 0 ∧ w = ratW T S γ + u + r := by sorry
