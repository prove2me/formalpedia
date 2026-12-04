-- Prove2me | Theorems.hex_2f.hex_2a.Thm_GlobalTheory_FinIsoGrp_cj_unitary
-- name    : GlobalTheory.FinIsoGrp.cj_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:45:46.958501+00:00
-- url     : https://prove2.me/theorems/2f2a3cb2-1e4b-5293-a516-f218795929d4
-- title:
--   Fin Iso Grp: cj unitary
-- statement:
--   The Fin Iso Grp construction uses the cj unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L40-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicUnitaryGroupIso.lean#L40-L66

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

theorem GlobalTheory.FinIsoGrp.cj_unitary (σ : R →+* R) (e : R) (he : e * e = e) (hσ : σ e = e) (a : Matrix m n R) (b : Matrix n m R)
    (hab : a * b = e • (1 : Matrix m m R)) (hea : e • a = a)
    (J : Matrix n n R) (J' : Matrix m m R) (hJ : cT σ a * J' * a = e • J) (g : Matrix n n R) (hg : cT σ g * J * g = J) :
    cT σ (1 + a * (g - 1) * b) * J' * (1 + a * (g - 1) * b) = J' := by sorry
