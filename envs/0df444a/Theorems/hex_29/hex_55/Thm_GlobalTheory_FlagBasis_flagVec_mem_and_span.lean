-- Prove2me | Theorems.hex_29.hex_55.Thm_GlobalTheory_FlagBasis_flagVec_mem_and_span
-- name    : GlobalTheory.FlagBasis.flagVec_mem_and_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:17:02.264595+00:00
-- url     : https://prove2.me/theorems/29555031-a679-546d-8881-42cc82ead5ef
-- title:
--   Flag Basis: flag Vec mem and span
-- statement:
--   The Flag Basis construction uses the flag Vec mem and span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagVecMemAndSpan.lean#L7-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagVecMemAndSpan.lean#L7-L71

import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_70.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagVecMemAndSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis

theorem GlobalTheory.FlagBasis.flagVec_mem_and_span (I : AutInst) (g : ℕ) {ρ k : ℕ} (e0 f0 : Fin ρ → VA I) (z0 : VA I)
    (bw bwd : Fin k → VA I) (ew : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) :
    IsRefFrame I g e0 f0 z0 bw bwd ew → I.n = 2 * ρ + k + 1 →
      (∀ j, flagVec e0 f0 z0 bw bwd j ∈ I.Lf) ∧
        ∀ y ∈ I.Lf, InMod I g (Set.range fun j : Fin I.n => flagVec e0 f0 z0 bw bwd j.val) y := by sorry
