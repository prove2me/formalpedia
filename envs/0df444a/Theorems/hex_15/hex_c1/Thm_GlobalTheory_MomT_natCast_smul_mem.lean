-- Prove2me | Theorems.hex_15.hex_c1.Thm_GlobalTheory_MomT_natCast_smul_mem
-- name    : GlobalTheory.MomT.natCast_smul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:18:26.675958+00:00
-- url     : https://prove2.me/theorems/15c180fa-6a3a-5413-bd40-4ab8189bd7d0
-- title:
--   Mom T: nat Cast smul mem
-- statement:
--   The Mom T construction uses the nat Cast smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLiftHalfLatticeRational.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLiftHalfLatticeRational.lean#L14-L16

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory GlobalTheory.MomT

theorem GlobalTheory.MomT.natCast_smul_mem {E : Type} [Field E] [NumberField E] {a b : ℕ} (M : Submodule (𝓞 E) (HomE E a b)) (n : ℕ)
    {y : HomE E a b} (hy : y ∈ M) : (n : E) • y ∈ M := by sorry
