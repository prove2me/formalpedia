-- Prove2me | Theorems.hex_29.hex_2d.Thm_Formalism_MainNotions_BridgeLemma_poly_decay_indefinite_unitary
-- name    : Formalism.MainNotions.BridgeLemma.poly_decay_indefinite_unitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:03:21.931084+00:00
-- url     : https://prove2.me/theorems/292dc61c-21e0-5a7c-910f-f44ca6c4bdc6
-- title:
--   Bridge Lemma: poly decay indefinite unitary
-- statement:
--   The Bridge Lemma construction uses the poly decay indefinite unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L895-L941
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/TraceConjMulEqHilbertSchmidt.lean#L895-L941

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.MainNotions.BridgeLemma.poly_decay_indefinite_unitary (D : Formalism.BasicNotions.D7) (ha2 : adm2 D) (h1 : DiscreteSeriesDecayBound D) (k r : ℕ)
    (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ) (hlam : Formalism.QuantumDeterminants.IsHCParam lam)
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) (hσ : IsDSHpk k r ε lam σ)
    (h : ℝ) (hgap : Formalism.QuantumDeterminants.GapAtLeast ε lam h)
    (hth : 120 * ((2 * r + k + 1 : ℕ) : ℝ) * ((min (pOf ε) (qOf ε) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h)
    (hq : 1 ≤ min (pOf ε) (qOf ε)) (w : H) (hw : IsLowUnitH k r ε lam σ w)
    (x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hx : x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) :
    ‖⟪w, σ x w⟫_ℂ‖ ≤
      Real.sqrt ((2 * r + k + 1 : ℕ) : ℝ) ^ (h / (8 * Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ)))) *
        Real.exp (h / (8 * Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ))) /
          Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ))) *
        Real.sqrt (Formalism.REAL.hs x) ^ (-(h / (8 * Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ))))) := by sorry
