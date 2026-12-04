-- Prove2me | Theorems.hex_13.hex_b4.Thm_UpperTheory_Reformulated_B_OrthogonalGroupLemmas_lat_gen
-- name    : UpperTheory.Reformulated.B.OrthogonalGroupLemmas.lat_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:28:05.847189+00:00
-- url     : https://prove2.me/theorems/13b41cf2-3d4a-5030-84e6-dc3042af9f9a
-- title:
--   Orthogonal Group Lemmas: lat gen
-- statement:
--   The Orthogonal Group Lemmas construction uses the lat gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OrthogonalGroupLemmas.lean#L78-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OrthogonalGroupLemmas.lean#L78-L109

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_94.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClosureSpanCoefficients
import Definitions.hex_72.hex_06.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrthogonalGroupLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.OrthogonalGroupLemmas.lat_gen :
    ∀ {F E : Type} [inst : Field F] [inst_1 : NumberField F] [inst_2 : Field E] [NumberField E] [inst_4 : Algebra F E]
      {n : ℕ} {Y : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n},
      Submodule.IsLattice E Y.L →
        ∃ (m : ℕ) (x : Fin m → ↥Y.L),
          Submodule.span ℤ (Set.range x) = ⊤ ∧
            ∀ (z : Fin n → GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E),
              z ∈ GlobalTheory.ThK.latHat Y ↔
                ∃ (a : Fin m → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F),
                  (∀ (i : Fin m), a i ∈ UpperTheory.Reformulated.B.OrthogonalGroupLemmas.Oh F) ∧ ∑ i : Fin m, a i • GlobalTheory.ThK.incV F (↑(x i) : Fin n → E) = z := by sorry
