-- Prove2me | Theorems.hex_06.hex_b7.Thm_GlobalTheory_TwistSpanExample_span_any
-- name    : GlobalTheory.TwistSpanExample.span_any
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:48:17.238853+00:00
-- url     : https://prove2.me/theorems/06b7cabf-0fa3-5152-b255-deed1ea41eb6
-- title:
--   Twist Span Example: span any
-- statement:
--   The Twist Span Example construction uses the span any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsSecNeZero.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsSecNeZero.lean#L17-L28

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_9e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasTrivialKernelIff
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_5c.hex_ea.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsSecNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.TwistSpanExample
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (D : DegPre R) {k : ℕ}

theorem GlobalTheory.TwistSpanExample.span_any (hk : 1 ≤ k) (α : D.X) : ∃ s : Fin (k ^ D.P.g) → D.SecB k α,
    ∀ (R' : Type) [CommRing R'] (f : R →+* R')
      (s' : LB.Sec (LB.LinComb D.P.L
        (fun i => (snd (Over.mk (Spec.map (CommRingCat.ofHom f))) D.P.A).left ≫ DegPre.famφB D α i)
        (DegPre.famε k))),
      ∃! r : Fin (k ^ D.P.g) → Γ(Spec (CommRingCat.of R'), ⊤), ∀ j, s'.f j = ∑ i,
          ((Over.mk (Spec.map (CommRingCat.ofHom f)) ⊗ D.P.A).left.presheaf.map (homOfLE le_top).op).hom
            ((fst (Over.mk (Spec.map (CommRingCat.ofHom f))) D.P.A).left.appTop.hom (r i)) *
          (pullSec D.P.L (DegPre.famφB D α) (DegPre.famε k) (s i)
            (snd (Over.mk (Spec.map (CommRingCat.ofHom f))) D.P.A).left).f j := by sorry
