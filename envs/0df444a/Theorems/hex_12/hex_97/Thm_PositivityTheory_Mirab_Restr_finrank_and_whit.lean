-- Prove2me | Theorems.hex_12.hex_97.Thm_PositivityTheory_Mirab_Restr_finrank_and_whit
-- name    : PositivityTheory.Mirab.Restr.finrank_and_whit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:56:51.262643+00:00
-- url     : https://prove2.me/theorems/1297bd68-477e-5e8f-aaa1-eeb69b4b66d1
-- title:
--   Restr: finrank and whit
-- statement:
--   The Restr construction uses the finrank and whit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RegularisedThetaMirabolic/CuspidalMirabolic/CuspidalRestrictsToInduced.lean#L210-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RegularisedThetaMirabolic/CuspidalMirabolic/CuspidalRestrictsToInduced.lean#L210-L261

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_58.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalWhittaker
import Definitions.hex_3e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_SemilocalMultiplicity_GelfandGraevMultOneHolds
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Definitions.hex_80.hex_3b.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_IndFacts
import Definitions.hex_69.hex_37.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_CuspidalRestrictsToInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Mirab PositivityTheory.Mirab.Restr
open ReciprocityTheory.Ty.Fin Formalism.L2.SG.GGMirabolic
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {d : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem PositivityTheory.Mirab.Restr.finrank_and_whit (ψ₀ : AddChar k ℂ) (hψ : ψ₀ ≠ 1) (ρ : Representation ℂ (GL (Fin d) k) V)
    (hi : ρ.IsIrreducible) (hc : GlobalTheory.FiniteGL.IsCuspidal ρ) :
    (Module.finrank ℂ V : ℂ) = ∏ i ∈ Finset.Ico 1 d, ((Fintype.card k : ℂ) ^ i - 1) ∧
      ∃ L : Module.Dual ℂ V, L ≠ 0 ∧ IsWhit ψ₀ ρ L := by sorry
