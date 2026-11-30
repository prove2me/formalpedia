-- Prove2me | Theorems.hex_28.hex_b1.Thm_Formalism_MainNotions_StandardLattice_rankMu0_of_CL
-- name    : Formalism.MainNotions.StandardLattice.rankMu0_of_CL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:51:01.325206+00:00
-- url     : https://prove2.me/theorems/28b1f437-1103-5218-b505-b77370642cd9
-- title:
--   Standard Lattice: rank Mu0 of CL
-- statement:
--   The Standard Lattice construction uses the rank Mu0 of CL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AdmittedWeylDimension.lean#L94-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AdmittedWeylDimension.lean#L94-L102

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_d2.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_AdmittedWeylDimension
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset Formalism.MainNotions.S
open scoped TensorProduct
attribute [instance] ColRep.nacg ColRep.ips

theorem Formalism.MainNotions.StandardLattice.rankMu0_of_CL (D : D7) (Lv : LevelData D) (h : LevelDataRankBound D Lv) (hW : AdmittedWeylDimension D) (u : D.what₂.Word)
    (hs : TrivStab D Lv u) (X : ColRep D Lv u) (hX : BaseWeightColumnCondition D Lv u X) :
    ((haveI := (D.mem u).A.Mu0_fd; Module.finrank ℂ (D.mem u).A.Mu0 : ℕ) : ℝ) =
      (Nat.card ((D.mem u).C.cls 0) : ℝ) * ∏ ρ, dimV (uColR D u ρ) := by sorry
