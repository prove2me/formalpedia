-- Prove2me | Theorems.hex_45.hex_e8.Thm_GlobalTheory_CuspRep_CsdInf_pInf_conj
-- name    : GlobalTheory.CuspRep.CsdInf.pInf_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:31:03.453135+00:00
-- url     : https://prove2.me/theorems/45e8bad6-2eaf-5d0b-814a-d3c3671814b6
-- title:
--   Csd Inf: p Inf conj
-- statement:
--   The Csd Inf construction uses the p Inf conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharConjSelfDualInfinityInfinitesimalIffFie.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharConjSelfDualInfinityInfinitesimalIffFie.lean#L50-L53

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_2f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharConjSelfDualInfinityInfinitesimalIffFie
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.FrobDense
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CsdInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.CuspRep.CsdInf.pInf_conj (k : Lˣ) :
    Units.map (pInf L).toMonoidHom (diagUnits L (Units.map (AlgEquiv.toRingEquiv (IsCMField.complexConj L)).toMonoidHom k)) =
      Units.map (starRingEnd (Cinf L)).toMonoidHom (Units.map (pInf L).toMonoidHom (diagUnits L k)) := by sorry
