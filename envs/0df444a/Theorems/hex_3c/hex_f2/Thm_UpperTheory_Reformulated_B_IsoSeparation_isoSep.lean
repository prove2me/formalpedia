-- Prove2me | Theorems.hex_3c.hex_f2.Thm_UpperTheory_Reformulated_B_IsoSeparation_isoSep
-- name    : UpperTheory.Reformulated.B.IsoSeparation.isoSep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:47:23.006085+00:00
-- url     : https://prove2.me/theorems/3cf279b4-5c91-52ac-9f6b-46072ec0c7d7
-- title:
--   Iso Separation: iso Sep
-- statement:
--   The Iso Separation construction uses the iso Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsoSeparation.lean#L5-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsoSeparation.lean#L5-L20

import Mathlib
import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_f3.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleProjectionExists
import Definitions.hex_aa.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsoSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IsoSeparation.isoSep :
    ∀ {H M : Type} [inst : Group H] [inst_1 : TopologicalSpace H] [inst_2 : IsTopologicalGroup H] [inst_3 : AddCommGroup M]
      [inst_4 : _root_.Module ℂ M] {ρ : Representation ℂ H M} {Y : Submodule ℂ M} {σ : GlobalTheory.CuspRep.SmIrr H},
      UpperTheory.V.Hi.IsoSum ρ Y σ →
        ∀ {F : M},
          F ∈ Y →
            F ≠ (0 : M) →
              ∃ (p : M →ₗ[ℂ] σ.V),
                (∀ (g : H),
                    ∀ y ∈ Y,
                      (p : M → σ.V) (((ρ : H → M →ₗ[ℂ] M) g : M → M) y) =
                        ((σ.ρ : H → σ.V →ₗ[ℂ] σ.V) g : σ.V → σ.V) ((p : M → σ.V) y)) ∧
                  (p : M → σ.V) F ≠ (0 : σ.V) := by sorry
