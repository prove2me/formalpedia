-- Prove2me | Theorems.hex_11.hex_a9.Thm_P2M_Formalism_MainNotions_BridgeLemma__family_gluing_bounds_of_beta_bea9da596f46
-- name    : P2M_Formalism_MainNotions_BridgeLemma__family_gluing_bounds_of_beta_bea9da596f46
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:58:13.268049+00:00
-- url     : https://prove2.me/theorems/11a9b71e-1fbf-559c-ab0b-5cc669ada61e
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  family gluing bounds of beta bea9da596f46: P2 M Formalism Main Notions Bridge Lemma  family gluing bounds of beta bea9da596f46
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  family gluing bounds of beta bea9da596f46 construction uses the P2 M Formalism Main Notions Bridge Lemma  family gluing bounds of beta bea9da596f46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsFinal.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsFinal.lean#L30-L33

import Definitions.hex_17.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTie
import Definitions.hex_ae.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneF
import Definitions.hex_a5.hex_50.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)

theorem P2M_Formalism_MainNotions_BridgeLemma__family_gluing_bounds_of_beta_bea9da596f46 (hAdm : VanishingOnXAndXPlus.AdmF Fm C1 X Y) (hAmp : FamilyAmplitudeBounds Fm C1) (hT : FamilyGramHypotheses Fm C1 X Y)
    (hBL : ∀ x (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairBetaLattice (Fm.D x i) u u') : RowsF Fm C1 X Y := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«family_gluing_bounds_of_beta» := P2M_Formalism_MainNotions_BridgeLemma__family_gluing_bounds_of_beta_bea9da596f46
