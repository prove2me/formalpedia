-- Prove2me | Theorems.hex_20.hex_4a.Thm_GlobalTheory_AdelicU_SelfDual_inclR_mem_intLoc
-- name    : GlobalTheory.AdelicU.SelfDual.inclR_mem_intLoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:34.042886+00:00
-- url     : https://prove2.me/theorems/204abb8d-1387-51e4-b099-cad8040e9cbd
-- title:
--   Self Dual: incl R mem int Loc
-- statement:
--   The Self Dual construction uses the incl R mem int Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L104-L107

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.AdelicU.SelfDual.inclR_mem_intLoc (v : HeightOneSpectrum (𝓞 F)) {e : E} (h : e ∈ (algebraMap (𝓞 E) E).range) :
    inclR (Fv F v) e ∈ intLoc F E v := by sorry
