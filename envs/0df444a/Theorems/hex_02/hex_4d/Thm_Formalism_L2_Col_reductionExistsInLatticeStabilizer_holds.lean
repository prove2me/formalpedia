-- Prove2me | Theorems.hex_02.hex_4d.Thm_Formalism_L2_Col_reductionExistsInLatticeStabilizer_holds
-- name    : Formalism.L2.Col.reductionExistsInLatticeStabilizer_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:08:55.768575+00:00
-- url     : https://prove2.me/theorems/024dc924-f159-5ebf-96a4-02ea093d8245
-- title:
--   Col: reduction Exists In Lattice Stabilizer holds
-- statement:
--   The Col construction uses the reduction Exists In Lattice Stabilizer holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionExistsInLatticeStabilizerHolds.lean#L187-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionExistsInLatticeStabilizerHolds.lean#L187-L282

import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))

theorem Formalism.L2.Col.reductionExistsInLatticeStabilizer_holds (σ : X.K →+* ℂ) (m2 : ℕ) : ReductionExistsInLatticeStabilizer Ch sel mu cst σ m2 := by sorry
