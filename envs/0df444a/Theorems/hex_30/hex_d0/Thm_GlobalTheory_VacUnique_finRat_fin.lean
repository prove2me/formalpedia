-- Prove2me | Theorems.hex_30.hex_d0.Thm_GlobalTheory_VacUnique_finRat_fin
-- name    : GlobalTheory.VacUnique.finRat_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:45:51.51505+00:00
-- url     : https://prove2.me/theorems/30d05ee5-2d5c-5c69-976c-ad43781054aa
-- title:
--   Vac Unique: fin Rat fin
-- statement:
--   The Vac Unique construction uses the fin Rat fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/OmAtSmulRight.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/OmAtSmulRight.lean#L88-L89

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacUnique
open GlobalTheory.FockCompare
variable {D : D7}

theorem GlobalTheory.VacUnique.finRat_fin (S T : HSp D) (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    (finRat S T γ).map (finPart D) = (ratW T S γ).map (finPart D) := by sorry
