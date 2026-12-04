-- Prove2me | Theorems.hex_13.hex_d4.Thm_Formalism_L2_G_RelativeIndexFlags_Core_int_to_span
-- name    : Formalism.L2.G.RelativeIndexFlags.Core.int_to_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:01.776002+00:00
-- url     : https://prove2.me/theorems/13d4a0fd-08bd-5caa-8327-f9edd0c9ddab
-- title:
--   Core: int to span
-- statement:
--   The Core construction uses the int to span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentOfIntegralModels.lean#L225-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentOfIntegralModels.lean#L225-L250

import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {LL : Type} [Field LL]
  (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (lam : Tau → DomWeight (P.m + 1))
  (M N : Tau → GL (Fin (P.m + 1)) LL) (embLL : LL →+* ℂ)

theorem Formalism.L2.G.RelativeIndexFlags.Core.int_to_span (hodd : ∀ (m : ℕ) (lam : Fin (m + 1) → ℤ), Antitone lam → OddFact (K := ℂ) ℤ m lam)
    (hw : WtTie P rfl pos lam) (G : Tau → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ) (R0 : Subring LL)
    (Pp : MvPolynomial (Tau × Fin (P.m + 1) × Fin (P.m + 1)) ℂ) (hP : Pp ∈ IntSpanG embLL R0 lam) :
    ∃ Q ∈ Submodule.span R0 (genSet P rfl pos N), ∀ z : Frames G,
      evC P rfl pos G (mcOf M embLL) (map embLL Q) z = fnOf G (shiftOf lam) (kcOf M N embLL) Pp z := by sorry
