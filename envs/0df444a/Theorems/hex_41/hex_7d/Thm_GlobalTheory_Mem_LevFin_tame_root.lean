-- Prove2me | Theorems.hex_41.hex_7d.Thm_GlobalTheory_Mem_LevFin_tame_root
-- name    : GlobalTheory.Mem.LevFin.tame_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:09:45.042715+00:00
-- url     : https://prove2.me/theorems/417df00a-b626-54fd-9867-6036e35f8ce7
-- title:
--   Lev Fin: tame root
-- statement:
--   The Lev Fin construction uses the tame root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L223-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L223-L235

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.CongLevel GlobalTheory.GO.ChRoot
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevFin
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
    {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
    {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}

theorem GlobalTheory.Mem.LevFin.tame_root {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
    (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (a : 𝓞 E ⧸ P.asIdeal) (j : ℕ) (d : ℕ → E)
    (h : ψ a * ∏ i ∈ Finset.range j, LocE.unitV (χ i) (d i) ≠ 0) :
    IsOfFinOrder (ψ a * ∏ i ∈ Finset.range j, LocE.unitV (χ i) (d i)) := by sorry
