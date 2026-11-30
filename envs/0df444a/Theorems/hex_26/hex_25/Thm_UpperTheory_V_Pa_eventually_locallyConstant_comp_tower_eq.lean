-- Prove2me | Theorems.hex_26.hex_25.Thm_UpperTheory_V_Pa_eventually_locallyConstant_comp_tower_eq
-- name    : UpperTheory.V.Pa.eventually_locallyConstant_comp_tower_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:32:33.097341+00:00
-- url     : https://prove2.me/theorems/2625e179-9410-5d92-83f3-65a7b41b0152
-- title:
--   Pa: eventually locally Constant comp tower eq
-- statement:
--   The Pa construction uses the eventually locally Constant comp tower eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/EventuallyLocallyConstantCompTowerEq.lean#L6-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/EventuallyLocallyConstantCompTowerEq.lean#L6-L39

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Definitions.hex_a4.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_EventuallyLocallyConstantCompTowerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.eventually_locallyConstant_comp_tower_eq :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (Λ : Lim T) (Z : Type) (ρ : G0.G₀ → Z), IsLocallyConstant ρ → ∀ᶠ N in (Λ.U : Filter ℕ), ∀ g, ρ ((T.h N).p₀ (Λ.π0 N g)) = ρ (Λ.h.p₀ (Λ.πo0 g)) := by sorry
