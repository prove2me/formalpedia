-- Prove2me | Theorems.hex_11.hex_2c.Thm_GlobalTheory_SplitHeckeLabel_mul_mem_intAf
-- name    : GlobalTheory.SplitHeckeLabel.mul_mem_intAf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:57:40.328124+00:00
-- url     : https://prove2.me/theorems/112c975b-85a6-5cf3-90b1-cc2a53434ade
-- title:
--   Split Hecke Label: mul mem int Af
-- statement:
--   The Split Hecke Label construction uses the mul mem int Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoordLattice.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoordLattice.lean#L43-L44

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeElementaryDivisors
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfValued
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix Formalism.L2.Theta
  Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.SplitHeckeLabel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" F => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F

theorem GlobalTheory.SplitHeckeLabel.mul_mem_intAf {a b : 𝔸 F} (ha : a ∈ intAf F) (hb : b ∈ intAf F) : a * b ∈ intAf F := by sorry
