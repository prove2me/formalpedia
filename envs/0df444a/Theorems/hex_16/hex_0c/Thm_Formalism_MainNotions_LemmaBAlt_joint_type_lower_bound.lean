-- Prove2me | Theorems.hex_16.hex_0c.Thm_Formalism_MainNotions_LemmaBAlt_joint_type_lower_bound
-- name    : Formalism.MainNotions.LemmaBAlt.joint_type_lower_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:15:31.523517+00:00
-- url     : https://prove2.me/theorems/160cfb30-2873-54b4-9cb3-09515462f282
-- title:
--   Lemma BAlt: joint type lower bound
-- statement:
--   The Lemma BAlt construction uses the joint type lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L190-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L190-L213

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.joint_type_lower_bound (D : Formalism.BasicNotions.D7) (hB2 : PathWeightComponents D)
    (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (S : UniformizedDVR p O)
    (N r K : ℕ) [NeZero r] [NeZero K]
    (LL : Letters (Fin N)) (B : Fin N → ℕ) (om : Fin N → ℕ) (hK : N + r ≤ K) (h1 : StrictAnti om) (h2 : ∀ i, 0 < om i)
    (nu : Fin (N + 1) → Fin r → ℤ) (ka : Fin (N + 1) → Fin K → ℤ)
    (hP : ∃ P : PPath (r + K) N LL B, P.mu = joinPT nu ka)
    (I' : ℤ → Finset (Fin r)) (I'' : ℤ → Finset (Fin K)) (hI' : IsSt nu I') (hI'' : IsSt ka I'') :
    ∃ I : ℤ → Finset (Fin (r + K)),
      (∀ m ∈ (Psi O (joinPT nu ka) I).support,
        (∑ c ∈ colRange (joinPT nu ka), oc om (joinPT nu ka) c) ≤ monWt LL om m) ∧
      weightedHomogeneousComponent (symWt (r := r) (K := K) LL om)
          (∑ c ∈ colRange (joinPT nu ka), oc om (joinPT nu ka) c) (Psi O (joinPT nu ka) I) =
        PsiPl O nu I' * PsiTan O ka I'' := by sorry
