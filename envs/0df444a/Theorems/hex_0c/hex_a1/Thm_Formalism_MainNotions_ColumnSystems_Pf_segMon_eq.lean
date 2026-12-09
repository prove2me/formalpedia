-- Prove2me | Theorems.hex_0c.hex_a1.Thm_Formalism_MainNotions_ColumnSystems_Pf_segMon_eq
-- name    : Formalism.MainNotions.ColumnSystems.Pf.segMon_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:23:12.982396+00:00
-- url     : https://prove2.me/theorems/0ca1bd13-8e49-595a-9bb7-f33a6d895fe5
-- title:
--   Pf: seg Mon eq
-- statement:
--   The Pf construction uses the seg Mon eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SegmentBlockOfMonomial.lean#L85-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SegmentBlockOfMonomial.lean#L85-L186

import Definitions.hex_ab.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_DensitySumsAndDomination
import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (O : Type) [CommRing O] [IsDomain O] (C0 CE1 CE2 : ℝ) (X : Loc) (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.segMon_eq (ju : Fin (X.seg C0 CE1 CE2 j).t → ℕ) (jp : ℕ) (du : Fin (2 * segS X.TT j + 1) → ℕ) (A : MonH X)
    (γ : Fin X.m → ℕ)
    (hz0 : ∀ i : Fin (segS X.TT j), (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma →
      coarseA X.p (X.seg C0 CE1 CE2 j) (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A) i - (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A).w i =
        z0A C0 CE1 CE2 X j A i)
    (hy0 : A ((topEnd X j, false), 0) = 0) (hγ : ∀ c : Fin X.m, A ((topEnd X j, false), c.succ) = γ c) :
    segMon O X j A =
      digitMon (KK O) C0 CE1 CE2 X j (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A) *
        sTopMon (KK O) X.p C0 CE1 CE2 X j (segmentBlockOfMonomial C0 CE1 CE2 X j ju jp du A) *
      (ioA (KK O) X.p C0 CE1 CE2 X j (rename (chainEmb (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t)
          (mEps (KK O) (ezA C0 CE1 CE2 X j A) (eyA C0 CE1 CE2 X j A) (axA X j A))) *
        ioA (KK O) X.p C0 CE1 CE2 X j (∏ l : Fin (X.seg C0 CE1 CE2 j).t,
          (MvPolynomial.X (scalZ (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.castSucc l)) ^
              z0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l) *
            MvPolynomial.X (scalS (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.castSucc l)) ^
              y0A C0 CE1 CE2 X j A (uTop (X.seg C0 CE1 CE2 j) l))) *
        ioA (KK O) X.p C0 CE1 CE2 X j
          (MvPolynomial.X (scalZ (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t (Fin.last _)) ^ A ((topEnd X j, true), 0)) *
        ioA (KK O) X.p C0 CE1 CE2 X j (∏ c, MvPolynomial.X (xiVar (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t c) ^ γ c)) := by sorry
