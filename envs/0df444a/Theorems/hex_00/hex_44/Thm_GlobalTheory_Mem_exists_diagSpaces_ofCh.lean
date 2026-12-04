-- Prove2me | Theorems.hex_00.hex_44.Thm_GlobalTheory_Mem_exists_diagSpaces_ofCh
-- name    : GlobalTheory.Mem.exists_diagSpaces_ofCh
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:06:08.42518+00:00
-- url     : https://prove2.me/theorems/00441672-5188-5a8f-828a-26989845a57a
-- title:
--   Mem: exists diag Spaces of Ch
-- statement:
--   The Mem construction uses the exists diag Spaces of Ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDiagSpacesOfCh.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDiagSpacesOfCh.lean#L14-L23

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesNorm
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesOfCh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem

theorem GlobalTheory.Mem.exists_diagSpaces_ofCh : ∀ (P : PreCh) (L : LevCh P), ∃ (sp : @Spaces P.R L.host.F L.host.E _ _ _ _ L.host.cmStar _) (hT : letI := L.host.cmStar; sp.T = L.T P.u₀) (hY : letI := L.host.cmStar; ∀ j, j ≤ P.R.m → ∀ τ : L.host.E →+* ℂ, (sp.Y j).sig τ = sigYD P.R j) (hA : letI := L.host.cmStar; ∀ j, 0 < j → j < P.R.m → HasHyperbolicAuxiliaryFrame sp j) (hV : letI := L.host.cmStar; ∀ j, 1 ≤ j → j ≤ P.R.m → sp.Vneg j = false) (hz : letI := L.host.cmStar; (sp.X P.R.m).hT sp.z sp.z = (sp.T : L.host.E)), (letI := L.host.cmStar; DiagSpaces sp ∧ ∀ j, sp.Vneg j = false) ∧ (Pre.ofCh P L sp hT hY hA hV hz).R = P.R := by sorry
