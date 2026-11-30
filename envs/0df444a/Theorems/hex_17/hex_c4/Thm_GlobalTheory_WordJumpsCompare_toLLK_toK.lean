-- Prove2me | Theorems.hex_17.hex_c4.Thm_GlobalTheory_WordJumpsCompare_toLLK_toK
-- name    : GlobalTheory.WordJumpsCompare.toLLK_toK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:18:17.776441+00:00
-- url     : https://prove2.me/theorems/17c4b995-f625-4474-bf11-e16041989ce1
-- title:
--   Word Jumps Compare: to LLK to K
-- statement:
--   The Word Jumps Compare construction uses the to LLK to K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChiCrysOfConstituent.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChiCrysOfConstituent.lean#L55-L57

import Mathlib
import Definitions.hex_9a.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_UnramifiedLatticeEmbeddings
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_CrystallineWindowLifts
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WordJumpsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.HTW GlobalTheory.IndefiniteRowSideFullHecke
variable (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E))
  (hw : w ∈ placesOver D.host.E (D.nd.l i))

theorem GlobalTheory.WordJumpsCompare.toLLK_toK (c : D.nd.O i) :
    Br.toLLK (D.nbr i w hw) (toK D.nd i c) = (D.nbr i w hw).toLL c := by sorry
