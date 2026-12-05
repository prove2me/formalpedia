-- Prove2me | Theorems.hex_30.hex_4e.Thm_GlobalTheory_MuOffMove_level_notMem_rowSG
-- name    : GlobalTheory.MuOffMove.level_notMem_rowSG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:42:50.019766+00:00
-- url     : https://prove2.me/theorems/304e0b0d-975d-5ca4-9007-de8e194cae6d
-- title:
--   Mu Off Move: level not Mem row SG
-- statement:
--   The Mu Off Move construction uses the level not Mem row SG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelNotMemRowSG.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelNotMemRowSG.lean#L64-L69

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitOfConjPNe
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
open GlobalTheory GlobalTheory.MuOffMove
variable {X : Fields} {Pr : Primes X} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S}

theorem GlobalTheory.MuOffMove.level_notMem_rowSG (hPr : Pr.Ok) (hsel : IsSel X sel) {u : Pr.Word} (hS : Pr.T u ∈ S)
    {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ rowSG Pr sel mu) : (Pr.T u : 𝓞 X.E) ∉ P.asIdeal := by sorry
