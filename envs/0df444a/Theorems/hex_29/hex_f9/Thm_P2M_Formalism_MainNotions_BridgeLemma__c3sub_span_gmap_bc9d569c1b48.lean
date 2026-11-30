-- Prove2me | Theorems.hex_29.hex_f9.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_span_gmap_bc9d569c1b48
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3sub_span_gmap_bc9d569c1b48
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:11:48.804051+00:00
-- url     : https://prove2.me/theorems/29f98704-9b89-430f-9004-f40a48d49ca3
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3sub span gmap bc9d569c1b48: P2 M Formalism Main Notions Bridge Lemma  c3sub span gmap bc9d569c1b48
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3sub span gmap bc9d569c1b48 construction uses the P2 M Formalism Main Notions Bridge Lemma  c3sub span gmap bc9d569c1b48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L526-L541
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L526-L541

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]

theorem P2M_Formalism_MainNotions_BridgeLemma__c3sub_span_gmap_bc9d569c1b48 (γ : V ≃ₗ[K] V) (M : Submodule (𝓞 K) V) :
    (Submodule.span K ((Formalism.HermitianLatticesTheory.gmap γ M : Submodule (𝓞 K) V) : Set V)).restrictScalars (𝓞 K) =
      Formalism.HermitianLatticesTheory.gmap γ ((Submodule.span K (M : Set V)).restrictScalars (𝓞 K)) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3sub_span_gmap» := P2M_Formalism_MainNotions_BridgeLemma__c3sub_span_gmap_bc9d569c1b48
