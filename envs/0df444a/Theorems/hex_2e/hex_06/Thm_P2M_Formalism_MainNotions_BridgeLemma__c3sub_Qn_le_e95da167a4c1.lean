-- Prove2me | Theorems.hex_2e.hex_06.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_Qn_le_e95da167a4c1
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3sub_Qn_le_e95da167a4c1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:58:30.152653+00:00
-- url     : https://prove2.me/theorems/2e062324-af3d-5949-86fb-07968fa28187
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3sub Qn le e95da167a4c1: P2 M Formalism Main Notions Bridge Lemma  c3sub Qn le e95da167a4c1
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3sub Qn le e95da167a4c1 construction uses the P2 M Formalism Main Notions Bridge Lemma  c3sub Qn le e95da167a4c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L149-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L149-L192

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__c3sub_Qn_le_e95da167a4c1 (L0 : LatticeW D)
    (hP : ∀ M : LatticeW D, M ≤ L0 →
      Module.Finite (𝓞 D.host.E) M ∧ Module.Projective (𝓞 D.host.E) M ∧ finrank (𝓞 D.host.E) M ≤ D.R.k)
    (s : ℕ) (n : Fin 4 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (((latticeQuadruples D L0 s n).encard : ℕ∞) : ℝ≥0∞) ≤
      ((cntPrim (D.sp.X 0).hT L0 (D.R.k - s) (n 0) : ℕ∞) : ℝ≥0∞) *
        (levelWeight D (n 1) * (levelWeight D (n 2) * levelWeight D (n 3))) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3sub_Qn_le» := P2M_Formalism_MainNotions_BridgeLemma__c3sub_Qn_le_e95da167a4c1
