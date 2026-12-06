-- Prove2me | Theorems.hex_44.hex_6b.Thm_P2M_GlobalTheory_RegSch_Inhab_i__mem_c2b7307b2af2
-- name    : P2M_GlobalTheory_RegSch_Inhab_i__mem_c2b7307b2af2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:56:55.23255+00:00
-- url     : https://prove2.me/theorems/446be284-77d8-5fa5-87c2-50565f6db387
-- title:
--   P2 M Global Theory Reg Sch Inhab i  mem c2b7307b2af2: P2 M Global Theory Reg Sch Inhab i  mem c2b7307b2af2
-- statement:
--   The P2 M Global Theory Reg Sch Inhab i  mem c2b7307b2af2 construction uses the P2 M Global Theory Reg Sch Inhab i  mem c2b7307b2af2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L175-L177

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable {L' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)}

theorem P2M_GlobalTheory_RegSch_Inhab_i__mem_c2b7307b2af2 {a : Fin T'.rank → D.host.E} (ha : a ∈ L') : d.i₀ *ᵥ a ∈ sumLattice d L' := by sorry

alias «GlobalTheory».«RegSch».«Inhab».«i₀_mem» := P2M_GlobalTheory_RegSch_Inhab_i__mem_c2b7307b2af2
