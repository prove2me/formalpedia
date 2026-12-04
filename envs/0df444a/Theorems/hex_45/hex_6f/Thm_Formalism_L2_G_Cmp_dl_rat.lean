-- Prove2me | Theorems.hex_45.hex_6f.Thm_Formalism_L2_G_Cmp_dl_rat
-- name    : Formalism.L2.G.Cmp.dl_rat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:14:47.363304+00:00
-- url     : https://prove2.me/theorems/456fb85b-f1bb-508e-909c-11c6157a1624
-- title:
--   Cmp: dl rat
-- statement:
--   The Cmp construction uses the dl rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ProdMemSpan.lean#L86-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ProdMemSpan.lean#L86-L125

import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model
variable {O Kf LL : Type} [CommRing O] [Field Kf] [Algebra O Kf] [Field LL] (e : LL →+* Kf)

theorem Formalism.L2.G.Cmp.dl_rat (hinj : Function.Injective (algebraMap O Kf)) (m : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (g : GL (Fin (m + 1)) LL) :
    Dl0 O m lam (colSpan O ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map e)) ≤
      Submodule.span O {F | F ∈ Dl0 O m lam (colSpan O ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) LL).map e)) ∧
        ∃ Q : MvPolynomial (Fin (m + 1) × Fin (m + 1)) LL, map e Q = F} := by sorry
