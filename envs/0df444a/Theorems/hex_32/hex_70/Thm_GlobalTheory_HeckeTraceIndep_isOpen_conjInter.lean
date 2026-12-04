-- Prove2me | Theorems.hex_32.hex_70.Thm_GlobalTheory_HeckeTraceIndep_isOpen_conjInter
-- name    : GlobalTheory.HeckeTraceIndep.isOpen_conjInter
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:36:46.473483+00:00
-- url     : https://prove2.me/theorems/3270ee6f-ee64-54e2-aa88-9c706a01e055
-- title:
--   Hecke Trace Indep: is Open conj Inter
-- statement:
--   The Hecke Trace Indep construction uses the is Open conj Inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCompactSupportHfun.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCompactSupportHfun.lean#L27-L33

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentTrace
import Definitions.hex_78.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportHfun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeckeTraceIndep
variable {G : Type} [Group G]

theorem GlobalTheory.HeckeTraceIndep.isOpen_conjInter [TopologicalSpace G] [IsTopologicalGroup G] (K' : Subgroup G)
    (hK' : IsOpen (K' : Set G)) (s : Finset G) : IsOpen (conjInter K' s : Set G) := by sorry
