-- Prove2me | Theorems.hex_29.hex_e8.Thm_GlobalTheory_FinIsoGrp_mem_kerU
-- name    : GlobalTheory.FinIsoGrp.mem_kerU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:05:50.168931+00:00
-- url     : https://prove2.me/theorems/29e85cdf-06d2-53c9-bdba-5b60ea474c12
-- title:
--   Fin Iso Grp: mem ker U
-- statement:
--   The Fin Iso Grp construction uses the mem ker U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L71-L73

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinIsoGrp
open Formalism.UG
variable {R R₁ R₂ : Type} [CommRing R] [CommRing R₁] [CommRing R₂]
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem GlobalTheory.FinIsoGrp.mem_kerU (σ : R →+* R) (p : R →+* R₁) (J : Matrix n n R) (g : UJ σ J) :
    g ∈ kerU σ p J ↔ (g.1 : Matrix n n R).map p = 1 := by sorry
