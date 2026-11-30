-- Prove2me | Theorems.hex_3b.hex_b3.Thm_Formalism_L2_SG_SupportG_kind_eq_and_ktopP_ne_zero_of_ktopG_ne_zero
-- name    : Formalism.L2.SG.SupportG.kind_eq_and_ktopP_ne_zero_of_ktopG_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:40:46.055057+00:00
-- url     : https://prove2.me/theorems/3bb35674-56ce-535e-b8cb-a96c1dacca6e
-- title:
--   Support G: kind eq and ktop P ne zero of ktop G ne zero
-- statement:
--   The Support G construction uses the kind eq and ktop P ne zero of ktop G ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean#L110-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/SupportG.lean#L110-L121

import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SupportG
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.SupportG.kind_eq_and_ktopP_ne_zero_of_ktopG_ne_zero {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    {T T' : ℕ} {w w' : Point D.host.E (D.R.rS + 1)}
    (hf : (Function.mulSupport fun p => KtopP M δ T T' p w w').Finite) (h : KtopG M δ T T' w w' ≠ 0) :
    kind w = kind w' ∧ ∀ p, KtopP M δ T T' p w w' ≠ 0 := by sorry
