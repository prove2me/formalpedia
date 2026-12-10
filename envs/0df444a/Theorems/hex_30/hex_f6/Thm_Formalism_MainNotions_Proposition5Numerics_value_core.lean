-- Prove2me | Theorems.hex_30.hex_f6.Thm_Formalism_MainNotions_Proposition5Numerics_value_core
-- name    : Formalism.MainNotions.Proposition5Numerics.value_core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:31:35.91469+00:00
-- url     : https://prove2.me/theorems/30f657b2-fe47-5d74-beb4-a7b86dabba08
-- title:
--   Proposition5 Numerics: value core
-- statement:
--   The Proposition5 Numerics construction uses the value core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/Proposition5OfThreeParts.lean#L61-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/Proposition5OfThreeParts.lean#L61-L123

import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Theorems.hex_76.hex_3a.Thm_Formalism_MainNotions_Pf14_asm
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem Formalism.MainNotions.Proposition5Numerics.value_core {p : ℕ} [hpF : Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (S : UniformizedDVR p O) {n' r K m : ℕ} [NeZero n'] [NeZero r] (hk : m + 1 = r + K) (F : Frames n' r) {J : ℕ} [NeZero J]
    (Dt : SignedChainData p O r J) (dPl : TL J Dt.nL r → ℕ) (rho : TL J Dt.nL r × Fin (r + K) → ℕ)
    (F2 : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) (N0 : MvPolynomial (TL J Dt.nL r × Fin K) (KK O)) (k0 : KK O)
    (d : Fin n' → ℕ) (cP : ℕ) (CDn CDm large₂ : ℝ) (G : MvPolynomial (TV n' (m + 1)) (KK O))
    (hdeg : HasMultideg G d) (hGint : CoefGe p G 0) (hdd : Dt.d = dPl) (hc : Dt.c = (cP : ℝ))
    (n2 : 4 * (Dt.Dm + Dt.Dl + 3 * Dt.kp) < Dt.c) (n3 : 0 ≤ Dt.kp) (n4 : Dt.Dm + Dt.Dl + 3 * Dt.kp ≤ CDm * large₂)
    (hκ : (kapFl p (m + 1) d : ℝ) ≤ CDm * large₂) (hbig : (CDn + 3 * CDm) * large₂ < (cP : ℝ)) (hN0 : CoefGe p N0 0)
    (hk0 : leQ (vK p k0) (twiceValuationFactorialProduct p d - Dt.n0 + CDn * large₂))
    (hval : ∀ A ∈ Pol (KK O) r dPl, CoefGe p A 0 →
      geQ (vK p (fock G (asm F p O hk Dt.nL rho A N0) - k0 * Dt.Bform F2 A))
        ((cP : ℝ) + twiceValuationFactorialProduct p d - (kapFl p (m + 1) d : ℕ)))
    (Gp R : MvPolynomial (ML J Dt.nL r × Fin r) (KK O)) (g1 : CoefGe p Gp 0) (g3 : CoefGe p R (Dt.c - Dt.EE 2))
    (g4 : ∀ mo ∈ Gp.support ∪ R.support, Dt.ph (monomial mo 1) ∈ Pol (KK O) r Dt.d)
    (g6 : leQ (vK p (Dt.Bform F2 (Dt.ph (Gp + R)))) (Dt.EE 2 + 2 * Dt.kp + Dt.n0 - Dt.kp)) :
    ValLe (Kf := KK O) (p : O) ⌈(CDn + 2 * CDm) * large₂⌉₊
      ((p : KK O) ^ (kapFl p (m + 1) d) * fock G (asm F p O hk Dt.nL rho (Dt.ph Gp) N0) /
        (((∏ s, (d s).factorial : ℕ) : ℕ) : KK O)) := by sorry
